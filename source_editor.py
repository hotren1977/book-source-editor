#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
阅读书源编辑器 - Windows 桌面软件
================================================
界面风格完全沿用「IPTV管理」：深色电视墙配色、圆角控件、统计卡片、
分组 chips、卡片墙/列表双视图、卡片拖拽排序（幽灵跟随+滑动让位）、
拖到分组 chip 跨组移动、分组增删/双击改名/拖拽排序。

三页签：
  书源库   本地 data/sources.json 管理：分组/排序/单条编辑/查重/
           有效性检验（真实执行搜索请求+规则取数验证）/导入导出
  书源制作 输入小说站网址，自动分析搜索表单→搜索→详情→目录→正文，
           生成阅读3.0书源并自验证，可保存到书源库或导出JSON
  书源导入 导入本地/在线书源JSON，同样可分组/排序/编辑/查重/检验，
           另查与书源库重复，勾选后合并到书源库

书源字段原样保留：编辑只改表单里的已知字段，未知字段（如
homepageModules、ruleReview.enabled 等）往返不丢失。

打包 EXE（Windows）:
    pip install requests quickjs pycryptodome pyinstaller
    pyinstaller --onefile --windowed --name SourceEditor source_editor.py
运行目录带 data/ 文件夹（与 exe 同级）。
"""
import copy
import json
import os
import queue
import re
import sys
import threading
import time
import tkinter as tk
import urllib.request
import urllib.error
from concurrent.futures import ThreadPoolExecutor, as_completed
from html.parser import HTMLParser
from tkinter import filedialog, font as tkfont, messagebox, ttk
from urllib.parse import quote, unquote, urljoin, urlparse, urlencode

try:
    import requests
    HAS_REQUESTS = True
except ImportError:
    HAS_REQUESTS = False

APP_NAME = "阅读书源编辑器"
BASE_DIR = os.path.dirname(os.path.abspath(
    sys.executable if getattr(sys, "frozen", False) else __file__))
DATA_DIR = os.path.join(BASE_DIR, "data")
if not os.access(BASE_DIR, os.W_OK):
    # 装到 /opt 等只读位置时（如UOS deb包），数据放用户目录
    DATA_DIR = os.path.join(os.path.expanduser("~"), ".local",
                            "share", "source-editor", "data")
LIB_PATH = os.path.join(DATA_DIR, "sources.json")
STATUS_PATH = os.path.join(DATA_DIR, "status.json")
SETTINGS_PATH = os.path.join(DATA_DIR, "settings.json")

UA = ("Mozilla/5.0 (Linux; Android 10; K) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0.0.0 Mobile Safari/537.36")
DESKTOP_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
              "AppleWebKit/537.36 (KHTML, like Gecko) "
              "Chrome/124.0.0.0 Safari/537.36")
STATUS_TEXT = {"pending": "未测试", "testing": "测试中…", "ok": "有效",
               "fail": "失效", "unknown": "需JS判定", "dup": "重复",
               "libdup": "与库重复"}
TYPE_TEXT = {0: "文本", 1: "音频", 2: "图片", 3: "文件", 4: "视频"}

# ---------- 深色电视墙配色（与 IPTV管理 完全一致） ----------
BG = "#0b1220"
BG_PANEL = "#0e1626"
BG_CARD = "#121c30"
BG_HEAD = "#0d1524"
BG_INPUT = "#0f1930"
BG_CHIP = "#141f36"
BORDER = "#1a2740"
BORDER_HOVER = "#2a3d63"
TEXT = "#e8eef7"
MUTED = "#8b9bb4"
ACCENT = "#3b82f6"
ACCENT_DARK = "#2563eb"
SEL_BG = "#1d3a5f"
BG_CARD_HOVER = "#1a2742"
LOGO_BG = "#1b2947"
LOGO_BG_HOVER = "#22345c"
LOGO_BG_RGB = (27, 41, 71)
SCROLL_TRACK = "#16233d"
SCROLL_THUMB = ACCENT
OK_FG = "#2ecc8f"
FAIL_FG = "#ff6b6b"
TESTING_FG = "#5aa9ff"
WARN_FG = "#ffb84d"
FONT = "Microsoft YaHei UI" if sys.platform == "win32" \
    else "Noto Sans CJK SC"


def load_json_file(path, default):
    # 主文件损坏时依次回退 .bak 备份
    for cand in (path, path + ".bak"):
        try:
            with open(cand, encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            continue
    return default


_SAVE_LOCK = threading.Lock()


def save_json_file(path, data):
    """原子保存：唯一tmp写完+fsync后replace；旧文件留一份.bak。
    全局锁防并发写同一文件互相截断。失败抛异常由调用方提示。"""
    with _SAVE_LOCK:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = f"{path}.{os.getpid()}.{threading.get_ident()}.tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
                f.flush()
                os.fsync(f.fileno())
            if os.path.exists(path):
                try:
                    import shutil
                    shutil.copyfile(path, path + ".bak")
                except Exception:
                    pass
            os.replace(tmp, path)
        except Exception:
            try:
                os.remove(tmp)
            except Exception:
                pass
            raise


def load_settings():
    d = load_json_file(SETTINGS_PATH, {})
    return d if isinstance(d, dict) else {}


def save_settings(settings):
    try:
        save_json_file(SETTINGS_PATH, settings)
    except Exception:
        pass


# ---------------- 书源数据 ----------------
def _as_str(v):
    """任意值转字符串：None->''，list/tuple逗号拼接，其余str()。"""
    if v is None:
        return ""
    if isinstance(v, str):
        return v
    if isinstance(v, (list, tuple)):
        return ",".join(_as_str(x) for x in v if _as_str(x))
    return str(v)


def _source_type(src):
    """bookSourceType归一为int：字符串数字/'2'、float都认，异常回0。"""
    v = src.get("bookSourceType", 0) if isinstance(src, dict) else 0
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, int):
        return v
    try:
        return int(float(str(v).strip()))
    except (TypeError, ValueError):
        return 0


def norm_url(u):
    """查重用URL规范化：保留#标记（同站多源靠它区分）、去掉默认端口、
    query参数排序；路径大小写保留（不同路径不误判）。"""
    u = _as_str(u).strip()
    if not u:
        return ""
    p = urlparse(u)
    if p.scheme and p.netloc:
        scheme = p.scheme.lower()
        host = (p.hostname or "").lower()
        if ":" in host and not host.startswith("["):
            host = f"[{host}]"
        try:
            port = p.port
        except ValueError:
            port = None
        if (scheme, port) in (("http", 80), ("https", 443)):
            port = None
        auth = ""
        if p.username:
            auth = p.username + (f":{p.password}" if p.password
                                 else "") + "@"
        netloc = auth + host + (f":{port}" if port else "")
        path = p.path.rstrip("/") or "/"
        query = ""
        if p.query:
            pairs = sorted(p.query.split("&"))
            query = "?" + "&".join(pairs)
        frag = f"#{p.fragment}" if p.fragment else ""
        return f"{scheme}://{netloc}{path}{query}{frag}"
    return u.rstrip("/").lower()


def flag_on(src, field):
    """启用类字段：缺省视为开启（enabledSearch等旧源可能没有）；
    0/"false"/"0" 等非布尔写法也认作关闭，与编辑框勾选一致。"""
    v = src.get(field, True)
    if isinstance(v, str):
        return v.strip().lower() not in ("false", "0", "no")
    return v is not False and v != 0


FLAG_FIELDS = {"enabled": "enabled", "explore": "enabledExplore",
               "search": "enabledSearch"}


def groups_of(src):
    g = _as_str(src.get("bookSourceGroup"))
    parts = [x.strip() for x in re.split(r"[,;，；]", g) if x.strip()]
    return parts or ["未分组"]


def src_key(src):
    return norm_url(src.get("bookSourceUrl")) + "|" + \
        _as_str(src.get("bookSourceName"))


def parse_sources_text(text):
    """解析书源JSON文本：数组/单对象都接受，只保留含 bookSourceUrl 的。"""
    text = text.strip().lstrip("﻿")
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        # 部分源站JSON字符串里含裸控制字符，宽松解析
        data = json.loads(text, strict=False)
    # 兼容 {"sources":[...]} / {"data":{"sources":[...]}} 等包装，
    # 顶层是数字/null/字符串等非书源结构时返回空，不抛错
    for _ in range(5):
        if not isinstance(data, dict):
            break
        if data.get("bookSourceUrl"):
            # 本身就是单个书源（哪怕带 data/list 等未知字段）不拆包装
            data = [data]
            break
        inner = None
        for k in ("sources", "bookSources", "data", "list"):
            if isinstance(data.get(k), (list, dict)):
                inner = data[k]
                break
        if inner is None:
            data = [data]
            break
        data = inner
    if not isinstance(data, list):
        return []
    out = []
    for x in data:
        if isinstance(x, dict) and x.get("bookSourceUrl") not in \
                (None, ""):
            # 字段类型异常时归一，避免下游崩溃（数字URL/字符串类型等）
            if not isinstance(x["bookSourceUrl"], str):
                if isinstance(x["bookSourceUrl"],
                              (list, dict, bool)):
                    continue
                x["bookSourceUrl"] = str(x["bookSourceUrl"])
            x["bookSourceUrl"] = x["bookSourceUrl"].strip()
            if not x["bookSourceUrl"]:
                continue    # 纯空格URL等于没有URL
            if "bookSourceName" in x and \
                    not isinstance(x["bookSourceName"], str):
                x["bookSourceName"] = _as_str(x["bookSourceName"])
            if "bookSourceGroup" in x and \
                    not isinstance(x["bookSourceGroup"], str):
                x["bookSourceGroup"] = _as_str(x["bookSourceGroup"])
            if "bookSourceType" in x:
                x["bookSourceType"] = _source_type(x)
            # 旧格式规则可能是JSON字符串，转成对象以便编辑，导出仍是对象
            for g in ("ruleSearch", "ruleExplore", "ruleBookInfo",
                      "ruleToc", "ruleContent", "ruleReview"):
                v = x.get(g)
                if isinstance(v, str) and v.strip().startswith("{"):
                    try:
                        x[g] = json.loads(v)
                    except Exception:
                        pass
            out.append(x)
    return out


def dup_map(sources):
    """返回 {idx: 重复组key}，同 bookSourceUrl 规范化后相同即重复。"""
    seen, dups = {}, {}
    for i, s in enumerate(sources):
        if not isinstance(s, dict):
            continue
        k = norm_url(s.get("bookSourceUrl"))
        if not k:
            continue    # 空URL不互判重复
        if k in seen:
            dups[i] = k
            dups[seen[k]] = k
        else:
            seen[k] = i
    return dups


# ---------------- 网络 ----------------
def _read_limited(chunks, max_bytes, deadline):
    """流式读取：到 max_bytes 即停；慢滴响应超过总截止时间抛 Timeout。
    chunks 为可迭代的 bytes（requests iter_content / urllib 分块读）。"""
    buf, total = [], 0
    for chunk in chunks:
        if not chunk:
            continue
        if time.time() > deadline:
            raise TimeoutError("响应读取超时（慢滴）")
        buf.append(chunk)
        total += len(chunk)
        if total >= max_bytes:
            break
    return b"".join(buf)[:max_bytes]


class FetchResult(tuple):
    """(status, text, final_url) 三元组，另带 .charset（探测到的编码，
    含仅HTTP头声明的情况）。现有三元解包调用方不受影响。"""

    def __new__(cls, status, text, final, charset=None):
        self = super().__new__(cls, (status, text, final))
        self.charset = charset
        return self


def fetch(url, method="GET", body=None, headers=None, charset=None,
          timeout=15, session=None, max_bytes=32 * 1024 * 1024):
    """返回 FetchResult(status, text, final_url)，.charset 为探测编码。
    charset 为空时自动探测（HTTP头 -> meta -> utf-8/gbk兜底）。"""
    hdrs = {"User-Agent": UA,
            "Accept": "text/html,application/xhtml+xml,application/json,*/*"}
    if headers:
        hdrs.update(headers)
    if HAS_REQUESTS:
        req_fn = session.request if session is not None \
            else requests.request
        deadline = time.time() + max(timeout * 3, timeout + 5)
        try:
            r = req_fn(method, url, data=body, headers=hdrs,
                       timeout=timeout, allow_redirects=True,
                       stream=True)
        except requests.exceptions.SSLError:
            # 证书过期/自签/老TLS站点很多：降安全级别+跳过验证重试
            import ssl as _ssl
            import warnings
            from requests.adapters import HTTPAdapter
            ctx = _ssl.create_default_context()
            ctx.check_hostname = False
            ctx.verify_mode = _ssl.CERT_NONE
            try:
                ctx.set_ciphers("ALL:@SECLEVEL=0")
            except Exception:
                pass
            ctx.options |= getattr(_ssl, "OP_LEGACY_SERVER_CONNECT", 0)
            ctx.minimum_version = _ssl.TLSVersion.TLSv1

            class _LegacyAdapter(HTTPAdapter):
                def init_poolmanager(self, *a, **kw):
                    kw["ssl_context"] = ctx
                    return super().init_poolmanager(*a, **kw)

            legacy = requests.Session()
            legacy.mount("https://", _LegacyAdapter())
            if session is not None:
                legacy.cookies.update(session.cookies)
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                r = legacy.request(method, url, data=body,
                                   headers=hdrs, timeout=timeout,
                                   allow_redirects=True, verify=False,
                                   stream=True)
            if session is not None:
                session.cookies.update(legacy.cookies)
        try:
            raw = _read_limited(r.iter_content(65536), max_bytes,
                                deadline)
        finally:
            r.close()
        status, final = r.status_code, r.url
        ctype = r.headers.get("Content-Type", "")
    else:
        data = body.encode("utf-8") if isinstance(body, str) else body
        req = urllib.request.Request(url, data=data, headers=hdrs,
                                     method=method)
        deadline = time.time() + max(timeout * 3, timeout + 5)

        def _chunks(resp):
            while True:
                chunk = resp.read(65536)
                if not chunk:
                    return
                yield chunk

        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                raw = _read_limited(_chunks(r), max_bytes, deadline)
                status, final = r.status, r.geturl()
                ctype = r.headers.get("Content-Type", "")
        except urllib.error.HTTPError as e:
            raw = _read_limited(_chunks(e), max_bytes, deadline)
            status, final = e.code, url
            ctype = e.headers.get("Content-Type", "") if e.headers else ""
    enc = charset
    declared = bool(enc)
    if not enc:
        m = re.search(r"charset=([\w-]+)", ctype or "", re.I)
        enc = m.group(1) if m else None
        declared = bool(enc)
    if not enc:
        m = re.search(rb"<meta[^>]+charset=[\"']?([\w-]+)",
                      raw[:65536], re.I)
        enc = m.group(1).decode("ascii", "ignore") if m else None
        declared = bool(enc)
    if not enc:
        enc = "utf-8"
    if enc.lower() in ("gb2312", "gbk", "gb18030"):
        enc = "gb18030"
    try:
        text = raw.decode(enc, "replace")
    except (LookupError, UnicodeDecodeError):
        text = raw.decode("utf-8", "replace")
        enc = "utf-8"
    if not declared and "\ufffd" in text:
        # 无任何charset声明且utf-8解码出替换符：多半是GBK站，试gb18030
        alt = raw.decode("gb18030", "replace")
        if alt.count("\ufffd") < text.count("\ufffd"):
            text, enc = alt, "gb18030"
    return FetchResult(status, text, final, enc)


# ---------------- 迷你DOM与规则求值（Default/CSS/JSONPath子集） ----------------
VOID_TAGS = {"br", "img", "input", "meta", "link", "hr", "area", "base",
             "col", "embed", "source", "track", "wbr"}


class Node:
    # content: 文本与子节点按文档顺序交错存放（text() 顺序才正确）；
    # children/text_parts 保留兼容旧调用
    __slots__ = ("tag", "attrs", "children", "parent", "text_parts",
                 "content")

    def __init__(self, tag, attrs, parent):
        self.tag = tag
        self.attrs = attrs
        self.children = []
        self.parent = parent
        self.text_parts = []
        self.content = []

    def text(self):
        if self.tag in ("script", "style"):
            return ""
        parts, stack = [], list(reversed(self.content))
        while stack:
            item = stack.pop()
            if isinstance(item, str):
                parts.append(item)
            elif item.tag not in ("script", "style"):
                stack.extend(reversed(item.content))
        return "".join(parts)

    def iter_all(self):
        stack = [self]
        while stack:
            node = stack.pop()
            yield node
            stack.extend(reversed(node.children))

    def classes(self):
        return (self.attrs.get("class") or "").split()


class _DOMParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = Node("root", {}, None)
        self.stack = [self.root]

    # 隐含闭合：<li>One<li>Two 这类省略结束标签的写法
    _IMPLIED_CLOSE = {"li": {"li"}, "p": {"p"}, "tr": {"tr", "td", "th"},
                      "td": {"td", "th"}, "th": {"td", "th"},
                      "option": {"option"}, "dt": {"dt", "dd"},
                      "dd": {"dt", "dd"}}

    def handle_starttag(self, tag, attrs):
        closers = self._IMPLIED_CLOSE.get(tag)
        if closers:
            while len(self.stack) > 1 and \
                    self.stack[-1].tag in closers:
                self.stack.pop()
        node = Node(tag, {k.lower(): (v or "") for k, v in attrs},
                    self.stack[-1])
        self.stack[-1].children.append(node)
        self.stack[-1].content.append(node)
        if tag not in VOID_TAGS:
            self.stack.append(node)

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in VOID_TAGS and len(self.stack) > 1:
            self.stack.pop()

    def handle_endtag(self, tag):
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                break

    def handle_data(self, data):
        if data.strip():
            self.stack[-1].text_parts.append(data)
            self.stack[-1].content.append(data)


def parse_dom(html):
    p = _DOMParser()
    try:
        p.feed(html)
    except Exception:
        pass
    return p.root


def _pick(nodes, spec):
    """索引规格：.0 / .-1 / .1:3 / !0（排除）/ [0,2]索引表 / [-1]。"""
    if not spec:
        return nodes
    spec = spec.strip()
    if spec.startswith("[") and spec.endswith("]"):
        spec = spec[1:-1].strip()
    else:
        spec = spec.lstrip(".")
    if spec.startswith("!"):
        excl = set()
        for part in re.split(r"[:,]", spec[1:]):
            try:
                excl.add(int(part) % max(1, len(nodes)))
            except ValueError:
                pass
        return [n for i, n in enumerate(nodes) if i not in excl]
    if "," in spec:
        out = []
        for part in spec.split(","):
            try:
                i = int(part.strip())
            except ValueError:
                continue
            if -len(nodes) <= i < len(nodes):
                out.append(nodes[i])
        return out
    if ":" in spec:
        a, _, b = spec.partition(":")
        a, _, step = a.partition(":") if b.count(":") else (a, "", "")
        parts = spec.split(":")
        try:
            vals = [int(x) if x not in ("", "-", "+") else None
                    for x in parts[:3]]
            while len(vals) < 3:
                vals.append(None)
            return nodes[vals[0]:vals[1]:vals[2]]
        except ValueError:
            return nodes
    try:
        i = int(spec)
        return [nodes[i]] if -len(nodes) <= i < len(nodes) else []
    except ValueError:
        return nodes


def _doc_order(nodes):
    """按文档顺序排序并去重（逗号并集/&&并集用）。"""
    seen, uniq = set(), []
    for n in nodes:
        if id(n) not in seen:
            seen.add(id(n))
            uniq.append(n)
    if len(uniq) < 2:
        return uniq
    root = uniq[0]
    while root.parent is not None:
        root = root.parent
    order = {id(n): i for i, n in enumerate(root.iter_all())}
    if all(id(n) in order for n in uniq):
        uniq.sort(key=lambda n: order[id(n)])
    return uniq


def _nth_match(pos, expr):
    """pos为1基兄弟位置，expr为nth-child表达式。"""
    expr = expr.strip().lower().replace(" ", "")
    if expr == "odd":
        return pos % 2 == 1
    if expr == "even":
        return pos % 2 == 0
    if re.fullmatch(r"[+-]?\d+", expr):
        return pos == int(expr)
    m = re.fullmatch(r"([+-]?\d*)n([+-]\d+)?", expr)
    if not m:
        return False
    a_s, b_s = m.groups()
    a = 1 if a_s in ("", "+") else -1 if a_s == "-" else int(a_s)
    b = int(b_s) if b_s else 0
    if a == 0:
        return pos == b
    diff = pos - b
    return diff % a == 0 and diff // a >= 0


def _attr_match(actual, op, want, ci=False):
    if actual is None:
        return False
    if op is None:
        return True
    a, w = (actual.lower(), want.lower()) if ci else (actual, want)
    if op == "=":
        return a == w
    if op == "~=":
        return w != "" and w in a.split()
    if op == "|=":
        return a == w or a.startswith(w + "-")
    if op == "^=":
        return w != "" and a.startswith(w)
    if op == "$=":
        return w != "" and a.endswith(w)
    if op == "*=":
        return w != "" and w in a
    return False


def _split_top(text, sep):
    """按顶层分隔符切分（不拆 []() 与引号内）。"""
    parts, depth, quote, cur, i = [], 0, None, "", 0
    while i < len(text):
        ch = text[i]
        if quote:
            cur += ch
            if ch == quote:
                quote = None
            i += 1
            continue
        if ch in "\"'":
            quote = ch
            cur += ch
            i += 1
            continue
        if ch in "[(":
            depth += 1
        elif ch in "])":
            depth = max(0, depth - 1)
        if depth == 0 and text.startswith(sep, i):
            parts.append(cur)
            cur = ""
            i += len(sep)
            continue
        cur += ch
        i += 1
    parts.append(cur)
    return parts


def _select_segment(nodes, seg):
    """一个Default/CSS选择段，返回新节点列表。"""
    seg = seg.strip()
    if not seg:
        return nodes
    # CSS逗号并集（顶层逗号）
    if "," in seg and not re.match(r"^(class|id|tag|text)\.", seg):
        parts = [x.strip() for x in _split_top(seg, ",") if x.strip()]
        if len(parts) > 1:
            out = []
            for part in parts:
                out.extend(_select_segment(nodes, part))
            return _doc_order(out)
    out = []
    if seg == "children":
        for n in nodes:
            out.extend(n.children)
        return out
    m = re.match(r"^(class|id|tag|text)\.(.+)$", seg)
    if m and not seg.startswith("@"):
        kind, rest = m.groups()
        # class.a b c!0 / class.a.1 / class.a[-1] / tag.li[0,2] 等
        spec = ""
        sm = re.search(r"(\[[-\d,:]+\]|[.!:][-\d:]+)$", rest)
        if sm:
            spec, rest = sm.group(1), rest[:sm.start()]
        names = rest.split()
        name = names[0] if names else ""
        if kind != "class" and len(names) > 1:
            m = None
        else:
            for n in nodes:
                found = []
                for d in n.iter_all():
                    if d is n and kind != "text":
                        continue
                    if kind == "class" and all(
                            c in d.classes() for c in names):
                        found.append(d)
                    elif kind == "id" and d.attrs.get("id") == name:
                        found.append(d)
                    elif kind == "tag" and d.tag == name.lower():
                        found.append(d)
                    elif kind == "text" and name in d.text() and \
                            not any(name in c.text()
                                    for c in d.children):
                        found.append(d)
                out.extend(_pick(found, spec))
            return out
    # CSS子集：tag/*/ .cls/#id/[attr算子]/后代/>子级/+相邻/~兄弟/
    # :nth-child/:first-child/:not/:has/:contains，逗号并集在上处理
    seg = re.sub(r"\s*>\s*", " > ", seg)
    seg = re.sub(r"\s*\+\s*(?![^()]*\))", " + ", seg)
    seg = re.sub(r"\s*~\s*(?![^\[]*\])", " ~ ", seg)
    cur = nodes
    combinator = " "
    for part in seg.split():
        if part in (">", "+", "~"):
            combinator = part
            continue
        pseudos = []

        def _grab(pat, part=part):
            mm = re.search(pat, part)
            return mm

        # 逐个摘伪类（:not/:has/:contains内容可含空格时已被split拆开，
        # 这里只处理无空格写法，与既有行为一致）
        while True:
            nm = re.search(r":(nth-child|nth-last-child|nth-of-type|"
                           r"nth-last-of-type)\(([^)]+)\)"
                           r"|:(first-child|last-child|first-of-type|"
                           r"last-of-type|only-child)"
                           r"|:(not|has|contains|matches)\(([^)]*)\)",
                           part)
            if not nm:
                break
            pseudos.append(nm.group(0))
            part = part[:nm.start()] + part[nm.end():]
        mm = re.match(r"^([a-zA-Z][\w-]*|\*)?((?:[.#][\w-]+)*)"
                      r"((?:\[[^\]]+\])*)((?:[.!:][-\d:]+)?)$", part)
        if not mm:
            return []
        tag, clsids, attrs, spec = mm.groups()
        # p.0 / a.-1 / .blue.0：末尾纯数字class段实为索引
        cm = re.match(r"^(.*)\.(-?\d+)$", clsids or "")
        if cm and not spec:
            clsids, spec = cm.group(1), "." + cm.group(2)
        attr_conds = []
        for am in re.finditer(
                r"\[([\w-]+)(?:\s*([~|^$*]?=)\s*"
                r"(\"[^\"]*\"|'[^']*'|[^\]]*?)(?:\s+([isIS]))?)?\]",
                attrs or ""):
            k, op, v, flag = am.groups()
            if v is not None:
                v = v.strip()
                if len(v) >= 2 and v[0] == v[-1] and v[0] in "\"'":
                    v = v[1:-1]
            attr_conds.append((k.lower(), op, v or "",
                               (flag or "").lower() == "i"))
        nxt = []
        for n in cur:
            if combinator == "+" and n.parent is not None:
                sibs = n.parent.children
                i = sibs.index(n)
                pool = sibs[i + 1:i + 2]
            elif combinator == "~" and n.parent is not None:
                sibs = n.parent.children
                pool = sibs[sibs.index(n) + 1:]
            elif combinator == ">":
                pool = n.children
            else:
                pool = [d for d in n.iter_all() if d is not n]
            found = []
            for d in pool:
                if tag and tag != "*" and d.tag != tag.lower():
                    continue
                ok = True
                for c in re.findall(r"([.#])([\w-]+)", clsids or ""):
                    if c[0] == "." and c[1] not in d.classes():
                        ok = False
                    if c[0] == "#" and d.attrs.get("id") != c[1]:
                        ok = False
                if not ok:
                    continue
                if any(not _attr_match(d.attrs.get(k), op, v, ci)
                       for k, op, v, ci in attr_conds):
                    continue
                found.append(d)
            for pseudo in pseudos:
                if pseudo.startswith(":not("):
                    inner = pseudo[5:-1]
                    bad = set()
                    for d in found:
                        scope = d.parent if d.parent is not None else d
                        bad.update(id(x) for x in
                                   _select_segment([scope], inner))
                    found = [d for d in found if id(d) not in bad]
                elif pseudo.startswith(":has("):
                    inner = pseudo[5:-1]
                    found = [d for d in found
                             if _select_segment([d], inner)]
                elif pseudo.startswith(":contains("):
                    inner = pseudo[10:-1].strip("\"'")
                    found = [d for d in found if inner in d.text()]
                elif pseudo.startswith(":matches("):
                    inner = pseudo[9:-1].strip("\"'")
                    try:
                        rx = re.compile(inner)
                        found = [d for d in found
                                 if rx.search(d.text().strip())]
                    except re.error:
                        found = []
                else:
                    # 位置伪类按真实兄弟位置判定
                    kept = []
                    for d in found:
                        sibs = d.parent.children if d.parent else [d]
                        pos = sibs.index(d) + 1
                        same = [x for x in sibs if x.tag == d.tag]
                        tpos = same.index(d) + 1
                        if pseudo == ":first-child" and pos == 1:
                            kept.append(d)
                        elif pseudo == ":last-child" and \
                                pos == len(sibs):
                            kept.append(d)
                        elif pseudo == ":only-child" and \
                                len(sibs) == 1:
                            kept.append(d)
                        elif pseudo == ":first-of-type" and tpos == 1:
                            kept.append(d)
                        elif pseudo == ":last-of-type" and \
                                tpos == len(same):
                            kept.append(d)
                        elif pseudo.startswith(":nth-child(") and \
                                _nth_match(pos, pseudo[11:-1]):
                            kept.append(d)
                        elif pseudo.startswith(":nth-last-child(") and \
                                _nth_match(len(sibs) - pos + 1,
                                           pseudo[16:-1]):
                            kept.append(d)
                        elif pseudo.startswith(":nth-of-type(") and \
                                _nth_match(tpos, pseudo[13:-1]):
                            kept.append(d)
                        elif pseudo.startswith(":nth-last-of-type(") \
                                and _nth_match(len(same) - tpos + 1,
                                               pseudo[18:-1]):
                            kept.append(d)
                    found = kept
            nxt.extend(_pick(found, spec))
        cur = _doc_order(nxt) if combinator == " " else nxt
        combinator = " "
        if not cur:
            break
    return cur


def _own_text(node):
    return "".join(x for x in node.content if isinstance(x, str))


def _xpath_pred_ok(node, pred):
    """单个XPath谓词（不含位置谓词）判定，支持 and/or/not。"""
    pred = pred.strip()
    for part in _split_top(pred, " or "):
        if part.strip() != pred:
            if any(_xpath_pred_ok(node, x)
                   for x in _split_top(pred, " or ")):
                return True
            return False
        break
    parts = _split_top(pred, " and ")
    if len(parts) > 1:
        return all(_xpath_pred_ok(node, x) for x in parts)
    if pred.startswith("not(") and pred.endswith(")"):
        return not _xpath_pred_ok(node, pred[4:-1])
    m = re.fullmatch(r"@([\w-]+)\s*=\s*[\"']([^\"']*)[\"']", pred)
    if m:
        return node.attrs.get(m.group(1)) == m.group(2)
    m = re.fullmatch(r"@([\w-]+)", pred)
    if m:
        return m.group(1) in node.attrs
    m = re.fullmatch(r"contains\(@([\w-]+),\s*[\"']([^\"']*)[\"']\)",
                     pred)
    if m:
        return m.group(2) in node.attrs.get(m.group(1), "")
    m = re.fullmatch(r"starts-with\(@([\w-]+),\s*[\"']([^\"']*)[\"']\)",
                     pred)
    if m:
        return node.attrs.get(m.group(1), "").startswith(m.group(2))
    m = re.fullmatch(r"text\(\)\s*=\s*[\"']([^\"']*)[\"']", pred)
    if m:
        own = re.sub(r"\s+", " ", _own_text(node)).strip()
        full = re.sub(r"\s+", " ", node.text()).strip()
        return m.group(1) in (own, full)
    m = re.fullmatch(r"contains\(text\(\),\s*[\"']([^\"']*)[\"']\)",
                     pred)
    if m:
        return m.group(1) in _own_text(node) or \
            m.group(1) in node.text()
    m = re.fullmatch(r"(?:normalize-space\(\)|\.)\s*=\s*"
                     r"[\"']([^\"']*)[\"']", pred)
    if m:
        return re.sub(r"\s+", " ", node.text()).strip() == m.group(1)
    m = re.fullmatch(r"contains\((?:normalize-space\(\)|\.),\s*"
                     r"[\"']([^\"']*)[\"']\)", pred)
    if m:
        return m.group(1) in node.text()
    return True    # 不认识的谓词不误杀


def _xpath_elements(root, rule):
    """XPath子集：//tag[@attr='v'][text()='x']//tag2[n]/tag3、
    following-sibling::tag 等。"""
    rule = rule.strip()
    if rule.lower().startswith(("@xpath:",)):
        rule = rule[7:]
    # 按 / 与 // 切步（不拆谓词括号内）
    steps, depth, quote, cur, axis, i = [], 0, None, "", None, 0
    while i < len(rule):
        ch = rule[i]
        if quote:
            cur += ch
            if ch == quote:
                quote = None
            i += 1
            continue
        if ch in "\"'":
            quote = ch
            cur += ch
            i += 1
            continue
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth = max(0, depth - 1)
        if ch == "/" and depth == 0:
            if cur.strip():
                steps.append((axis or "/", cur.strip()))
            if rule.startswith("//", i):
                axis, i = "//", i + 2
            else:
                axis, i = "/", i + 1
            cur = ""
            continue
        cur += ch
        i += 1
    if cur.strip():
        steps.append((axis or "/", cur.strip()))
    if not steps:
        return []
    cur_nodes = [root]
    for axis, step in steps:
        step = step.strip()
        if step in (".", ""):
            continue
        if step == "..":
            cur_nodes = _doc_order(
                [n.parent for n in cur_nodes if n.parent])
            continue
        # 轴：following-sibling:: / preceding-sibling:: / parent::
        step_axis = axis
        am = re.match(r"^([\w-]+)::(.+)$", step)
        if am:
            step_axis, step = am.group(1), am.group(2)
        m = re.match(r"^([\w*.-]+)((?:\[[^\]]*\])*)$", step)
        if not m:
            return []
        tag, pred_text = m.groups()
        preds = re.findall(r"\[([^\]]*)\]", pred_text or "")
        nxt = []
        for n in cur_nodes:
            if step_axis == "//":
                pool = [d for d in n.iter_all() if d is not n]
            elif step_axis == "following-sibling":
                sibs = n.parent.children if n.parent else []
                pool = sibs[sibs.index(n) + 1:] if n in sibs else []
            elif step_axis == "preceding-sibling":
                sibs = n.parent.children if n.parent else []
                pool = sibs[:sibs.index(n)] if n in sibs else []
            elif step_axis == "parent":
                pool = [n.parent] if n.parent else []
            elif step_axis == "descendant":
                pool = [d for d in n.iter_all() if d is not n]
            elif step_axis == "child":
                pool = n.children
            else:
                pool = n.children
            found = [d for d in pool
                     if tag == "*" or d.tag == tag.lower()]
            for pred in preds:
                pred = pred.strip()
                if pred.isdigit() or pred == "last()" or \
                        re.fullmatch(r"position\(\)\s*=\s*\d+", pred):
                    # 位置谓词按父级分组（//li[1]是每个父的第一个li）
                    groups = {}
                    for d in found:
                        groups.setdefault(id(d.parent), []).append(d)
                    picked = []
                    for grp in groups.values():
                        if pred == "last()":
                            picked.append(grp[-1])
                        else:
                            idx = int(re.search(r"\d+", pred)
                                      .group()) - 1
                            if 0 <= idx < len(grp):
                                picked.append(grp[idx])
                    found = _doc_order(picked)
                else:
                    found = [d for d in found
                             if _xpath_pred_ok(d, pred)]
            nxt.extend(found)
        cur_nodes = _doc_order(nxt)
        if not cur_nodes:
            break
    return cur_nodes


_ATTR_SEG = re.compile(r"^(text|html|all|textNodes|ownText|href|src|"
                       r"[\w-]+)$")


def _apply_replace(val, pattern, repl):
    """##正则替换：$1回引用、$$字面$。"""
    def expand(m):
        out, i = "", 0
        while i < len(repl):
            if repl[i] == "$" and i + 1 < len(repl):
                nxt = repl[i + 1]
                if nxt == "$":
                    out += "$"
                    i += 2
                    continue
                if nxt.isdigit():
                    j = i + 1
                    while j < len(repl) and repl[j].isdigit():
                        j += 1
                    g = int(repl[i + 1:j])
                    if g <= (m.lastindex or 0):
                        out += m.group(g) or ""
                        i = j
                        continue
            out += repl[i]
            i += 1
        return out
    try:
        return re.sub(pattern, expand, val)
    except re.error:
        return val


def _node_value(node, attr, base_url=""):
    if attr == "text":
        return re.sub(r"\s+", " ", node.text()).strip()
    if attr == "ownText":
        return re.sub(r"\s+", " ", _own_text(node)).strip()
    if attr == "textNodes":
        return "\n".join(x.strip() for x in node.content
                         if isinstance(x, str) and x.strip())
    if attr == "html":
        return "".join(item if isinstance(item, str)
                       else _node_html(item)
                       for item in node.content).strip()
    if attr == "all":
        return _node_html(node)
    val = node.attrs.get(attr, "")
    if val and attr in ("href", "src"):
        val = urljoin(base_url, val)
    if val and attr == "srcset":
        val = val.split(",")[0].strip().split()[0] \
            if val.split(",")[0].strip() else ""
    return val


def eval_elements(root, rule):
    """规则取元素列表（不支持JS/正则AllInOne，返回[]）。"""
    rule = (rule or "").strip()
    if not rule or "@js" in rule or "<js>" in rule:
        return []
    reverse = rule.startswith("-")
    if reverse:
        rule = rule[1:]
    rule = rule.split("##")[0]
    for alt in rule.split("||"):
        alt = alt.strip()
        if not alt:
            continue
        if alt.startswith(("//", "@XPath", "@xpath")):
            alt = re.sub(r"/@[\w-]+$|/text\(\)$", "", alt)
            nodes = _xpath_elements(root, alt)
            if nodes:
                return nodes[::-1] if reverse else nodes
            continue
        if alt.startswith("@css:"):
            alt = alt[5:]
        # 去掉末尾属性段（含 data-original||src 式兜底的残段）
        segs = [s for s in alt.split("@") if s.strip()]
        if segs and _ATTR_SEG.match(segs[-1].strip()) and \
                not re.match(r"^(class|id|tag|text)\.",
                             segs[-1].strip()):
            segs = segs[:-1]
        nodes = [root]
        for seg in segs:
            merged = []
            for sub in seg.split("&&"):
                merged.extend(_select_segment(nodes, sub))
            nodes = _doc_order(merged)
            if not nodes:
                break
        if nodes:
            return nodes[::-1] if reverse else nodes
    return []


def eval_string(root, rule, base_url=""):
    rule = _as_str(rule).strip()
    if not rule or "@js" in rule or "<js>" in rule:
        return ""
    # JSON规则（root为dict/list时）
    if isinstance(root, (dict, list)):
        items = jsonpath_list(root, rule.split("##")[0])
        val = "\n".join(str(x) for x in items)
        if "##" in rule:
            parts = rule.split("##")
            if len(parts) >= 2 and parts[1]:
                val = _apply_replace(
                    val, parts[1], parts[2] if len(parts) > 2 else "")
        return val.strip()
    # ##正则替换（先摘出，&&拼接后再整体替换）
    replace = None
    if "##" in rule:
        parts = rule.split("##")
        rule = parts[0]
        if len(parts) >= 2 and parts[1]:
            replace = (parts[1], parts[2] if len(parts) > 2 else "")
    # 字段级 && 拼接：a@text&&b@text（段内&&并集在eval_elements处理，
    # 这里只处理每段都像完整字段规则的情况）
    if "&&" in rule:
        parts = [x.strip() for x in rule.split("&&") if x.strip()]
        if len(parts) > 1 and all(
                "@" in x or x.startswith(("//", "@css", "text.", "id.",
                                         "class.", "tag."))
                for x in parts):
            vals = [eval_string(root, x, base_url) for x in parts]
            val = " ".join(v for v in vals if v)
            if replace and val:
                val = _apply_replace(val, replace[0], replace[1])
            return val.strip()
    # 属性兜底：tag.img@data-original||src（逐元素取第一个非空属性）
    attr_list = None
    fm = re.search(r"@([\w-]+(?:\|\|[\w-]+)+)$", rule)
    if fm and not rule.startswith(("//", "@XPath", "@xpath")):
        cand = fm.group(1).split("||")
        # 末段必须是裸属性名（src/text/href等），否则是整规则||备选
        if cand[-1] in ("src", "href", "text", "html", "all",
                        "textNodes", "ownText", "title", "alt",
                        "value", "content") or \
                cand[-1].startswith("data-"):
            attr_list = cand
            rule = rule[:fm.start()] + "@" + cand[0]
    for alt in rule.split("||"):
        alt = alt.strip()
        if not alt:
            continue
        if alt.startswith(("//", "@XPath", "@xpath")):
            attr = "text"
            am = re.search(r"/?@([\w-]+)$", alt)
            if am and not alt.endswith("]"):
                attr, alt = am.group(1), alt[:am.start()]
            elif alt.endswith("/text()"):
                alt = alt[:-7]
            nodes = _xpath_elements(root, alt)
            vals = []
            for node in nodes:
                v = _node_value(node, attr, base_url)
                if v:
                    vals.append(v)
                    if attr not in ("html", "all", "textNodes"):
                        break
            if vals:
                val = "\n".join(vals)
                if replace:
                    val = _apply_replace(val, replace[0], replace[1])
                return val.strip()
            continue
        if alt.startswith("@css:"):
            alt = alt[5:]
        segs = [s for s in alt.split("@") if s.strip()]
        attr = "text"
        attrs = attr_list
        if segs and _ATTR_SEG.match(segs[-1].strip()) and \
                not re.match(r"^(class|id|tag|text)\.",
                             segs[-1].strip()):
            attr = segs[-1].strip()
            segs = segs[:-1]
            if not attrs:
                attrs = [attr]
        elif not attrs:
            attrs = [attr]
        nodes = [root]
        for seg in segs:
            merged = []
            for sub in seg.split("&&"):
                merged.extend(_select_segment(nodes, sub))
            nodes = _doc_order(merged)
            if not nodes:
                break
        if not nodes:
            continue
        # 多元素：html/all/textNodes/图片地址类逐个拼接，其余取首个非空
        multi = attrs[0] in ("html", "all", "textNodes") or \
            any(a in ("src", "href") or a.startswith("data-")
                for a in attrs) or \
            bool(re.search(r"\[[\-\d]+,[\-\d,]+\]|"
                           r"\[[\-\d]*:[\-\d]*\]", alt))
        vals = []
        for node in nodes:
            v = ""
            for a in attrs:
                v = _node_value(node, a, base_url)
                if v:
                    break
            if v:
                vals.append(v)
                if not multi:
                    break
        if vals:
            val = "\n".join(vals)
            if replace:
                val = _apply_replace(val, replace[0], replace[1])
            return val.strip()
    return ""


def _jp_filter_ok(item, expr):
    """JSONPath filter：@.id>1 / @.name=='x' / @.id / @=='x'。"""
    expr = expr.strip()
    m = re.fullmatch(
        r"@((?:\.[\w-]+|\['[^']+'\]|\[\"[^\"]+\"\])*)"
        r"\s*(==|!=|>=|<=|>|<|=~)?\s*(.*)", expr)
    if not m:
        return False
    path, op, raw = m.groups()
    val = item
    for key in re.findall(r"\.([\w-]+)|\['([^']+)'\]|\[\"([^\"]+)\"\]",
                          path or ""):
        k = next(x for x in key if x)
        if isinstance(val, dict) and k in val:
            val = val[k]
        else:
            return False
    if not op:
        return val not in (None, False, "", [])
    raw = raw.strip()
    if len(raw) >= 2 and raw[0] == raw[-1] and raw[0] in "\"'":
        want = raw[1:-1]
    elif raw in ("true", "false"):
        want = raw == "true"
    elif raw == "null":
        want = None
    else:
        try:
            want = float(raw)
            want = int(want) if want == int(want) else want
        except ValueError:
            want = raw
    try:
        if op == "==":
            return val == want or str(val) == str(want)
        if op == "!=":
            return val != want and str(val) != str(want)
        if op == "=~":
            return bool(re.search(str(want), str(val)))
        a, b = float(val), float(want)
        return {">": a > b, ">=": a >= b, "<": a < b,
                "<=": a <= b}[op]
    except (TypeError, ValueError, re.error):
        return False


def jsonpath_list(data, rule):
    """JSONPath子集：$.a.b[*] / $.a.* / $..key（文档序）/ 负索引 /
    切片 [0:2] / 索引表 [0,2] / filter [?(@.id>1)] / 无$前缀。"""
    rule = (rule or "").strip()
    rule = re.sub(r"^@json:", "", rule, flags=re.I)
    if rule.startswith("."):
        rule = "$" + rule
    if not rule.startswith("$"):
        if re.fullmatch(r"[\w-]+(\.[\w-]+|\[[^\]]*\])*", rule):
            rule = "$." + rule
        else:
            return []
    # 分词
    tokens, i, rest = [], 1, rule[1:]
    while i <= len(rest):
        if rest.startswith("..", i - 1):
            m = re.match(r"\.\.([\w-]+|\*)", rest[i - 1:])
            if m:
                tokens.append(("rec", m.group(1)))
                i += m.end()
                continue
            m = re.match(r"\.\.(\[[^\]]*\])", rest[i - 1:])
            if m:
                tokens.append(("recbracket", m.group(1)[1:-1]))
                i += m.end()
                continue
            break
        if rest.startswith(".", i - 1):
            m = re.match(r"\.([\w-]+|\*)", rest[i - 1:])
            if not m:
                break
            tokens.append(("key", m.group(1)))
            i += m.end()
            continue
        if rest.startswith("[", i - 1):
            # 找配对 ]（filter里可能有嵌套括号但无嵌套[]常见）
            depth, j, quote = 0, i - 1, None
            while j < len(rest):
                ch = rest[j]
                if quote:
                    if ch == quote:
                        quote = None
                elif ch in "\"'":
                    quote = ch
                elif ch == "[":
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            tokens.append(("bracket", rest[i:j]))
            i = j + 2
            continue
        break
    cur = [data]
    for kind, tok in tokens:
        nxt = []
        for item in cur:
            if kind in ("rec", "recbracket"):
                # 递归下降，文档序（先序遍历）
                stack = [item]
                # 用显式栈模拟先序：子节点逆序入栈
                order = []
                while stack:
                    x = stack.pop()
                    order.append(x)
                    if isinstance(x, dict):
                        stack.extend(reversed(list(x.values())))
                    elif isinstance(x, list):
                        stack.extend(reversed(x))
                for x in order:
                    if kind == "rec" and tok != "*":
                        if isinstance(x, dict) and tok in x:
                            nxt.append(x[tok])
                    elif kind == "rec":    # ..*
                        if isinstance(x, dict):
                            nxt.extend(x.values())
                        elif isinstance(x, list):
                            nxt.extend(x)
                    else:
                        nxt.extend(jsonpath_list(x, "$[" + tok + "]")
                                   if not tok.startswith("?")
                                   else [y for y in
                                         (x if isinstance(x, list)
                                          else [])
                                         if _jp_filter_ok(
                                             y, tok[2:-1]
                                             if tok.startswith("?(")
                                             else tok[1:])])
            elif kind == "key":
                if tok == "*":
                    if isinstance(item, list):
                        nxt.extend(item)
                    elif isinstance(item, dict):
                        nxt.extend(item.values())
                elif isinstance(item, dict) and tok in item:
                    nxt.append(item[tok])
                elif isinstance(item, list):
                    # $.list.name 式：对每个元素取键
                    for x in item:
                        if isinstance(x, dict) and tok in x:
                            nxt.append(x[tok])
            else:    # bracket
                t = tok.strip()
                if t == "*":
                    if isinstance(item, list):
                        nxt.extend(item)
                    elif isinstance(item, dict):
                        nxt.extend(item.values())
                elif t.startswith("?"):
                    expr = t[2:-1] if t.startswith("?(") and \
                        t.endswith(")") else t[1:]
                    pool = item if isinstance(item, list) else \
                        list(item.values()) if isinstance(item, dict) \
                        else []
                    nxt.extend(x for x in pool
                               if _jp_filter_ok(x, expr))
                elif ":" in t and not t.startswith(("'", '"')):
                    parts = [int(x) if x.strip() not in ("", "-", "+")
                             else None for x in t.split(":")[:3]]
                    while len(parts) < 3:
                        parts.append(None)
                    if isinstance(item, (list, str)):
                        nxt.extend(item[parts[0]:parts[1]:parts[2]])
                elif "," in t:
                    for part in t.split(","):
                        part = part.strip()
                        if len(part) >= 2 and part[0] in "\"'" and \
                                part[-1] == part[0]:
                            k = part[1:-1]
                            if isinstance(item, dict) and k in item:
                                nxt.append(item[k])
                        else:
                            try:
                                idx = int(part)
                            except ValueError:
                                continue
                            if isinstance(item, list) and \
                                    -len(item) <= idx < len(item):
                                nxt.append(item[idx])
                elif len(t) >= 2 and t[0] in "\"'" and t[-1] == t[0]:
                    k = t[1:-1]
                    if isinstance(item, dict) and k in item:
                        nxt.append(item[k])
                else:
                    try:
                        idx = int(t)
                    except ValueError:
                        continue
                    if isinstance(item, list) and \
                            -len(item) <= idx < len(item):
                        nxt.append(item[idx])
        cur = nxt
        if not cur:
            break
    # 末尾是列表时展开一层（$.data 返回数组本身也算列表）
    if len(cur) == 1 and isinstance(cur[0], list):
        return cur[0]
    return cur


def _is_json_rule(rule):
    r = (rule or "").strip()
    if r.startswith(("class.", "tag.", "id.", "text.", "@css")):
        return False
    return r.startswith(("$", "@JSon", "@json", "@JSON")) or bool(
        re.fullmatch(r"[\w-]+(\.[\w-]+|\[[^\]]*\])+", r))


# ---------------- 有效性检验 ----------------
def parse_headers(src):
    h = src.get("header") or ""
    if isinstance(h, dict):
        return {str(k): str(v) for k, v in h.items()}
    h = h.strip()
    if h.startswith("{"):
        try:
            d = json.loads(h)
            return {str(k).strip(): str(v).strip()
                    for k, v in d.items()
                    if "\n" not in str(v) and "\r" not in str(v)}
        except Exception:
            return {}
    return {}


# ---------------- JS引擎（QuickJS）+ Legado java接口模拟 ----------------
# 电脑端有效性检验用：执行 searchUrl/bookList/header 里的 @js/<js>，
# 模拟 java.ajax/get/put/getString/md5/base64、source、cookie、cache、
# org.jsoup 子集。webView/验证码/手动登录类仍无法判定。
try:
    import quickjs as _quickjs
    HAS_QUICKJS = True
except ImportError:
    HAS_QUICKJS = False

import base64 as _b64
import hashlib as _hashlib

_JS_LIB_CACHE = {}
_JS_LIB_LOCK = threading.Lock()


def _node_html(node):
    attrs = "".join(
        ' %s="%s"' % (k, str(v).replace("&", "&amp;")
                      .replace('"', "&quot;"))
        for k, v in node.attrs.items())
    if node.tag in VOID_TAGS:
        return f"<{node.tag}{attrs}>"
    inner = "".join(item if isinstance(item, str)
                    else _node_html(item) for item in node.content)
    return f"<{node.tag}{attrs}>{inner}</{node.tag}>"


def _elements_json(html, css):
    root = parse_dom(html or "")
    nodes = eval_elements(root, "@css:" + css) if css else [root]
    out = []
    for n in nodes[:200]:
        out.append({"tag": n.tag, "html": _node_html(n),
                    "text": re.sub(r"\s+", " ", n.text()).strip(),
                    "attrs": n.attrs})
    return json.dumps(out, ensure_ascii=False)


_JS_PRELUDE = r"""
var __vars = {}, __cache = {}, __cookies = {};
if (!Array.prototype.toArray) {
  Array.prototype.toArray = function() { return this; }; }
function __mkEl(d) {
  var el = {__d: d};
  el.text = function() { return d.text; };
  el.html = function() { return d.html; };
  el.outerHtml = function() { return d.html; };
  el.attr = function(k) { return (d.attrs && d.attrs[k]) || ""; };
  el.hasAttr = function(k) { return !!(d.attrs && k in d.attrs); };
  el.select = function(css) {
    return __mkEls(JSON.parse(__py_select(d.html, css))); };
  el.selectFirst = function(css) { var e = el.select(css);
    return e.size() ? e.get(0) : null; };
  el.getElementsByClass = function(c) { return el.select("." + c); };
  el.getElementsByTag = function(t) { return el.select(t); };
  el.getElementById = function(i) { return el.selectFirst("#" + i); };
  el.children = function() { return el.select("> *"); };
  el.tagName = function() { return d.tag; };
  el.toString = function() { return d.html; };
  return el;
}
function __mkEls(arr) {
  var els = arr.map(__mkEl);
  els.size = function() { return els.length; };
  els.get = function(i) { return els[i]; };
  els.first = function() { return els[0] || null; };
  els.last = function() { return els[els.length - 1] || null; };
  els.text = function() { return els.map(function(e){return e.text();})
    .join(" "); };
  els.html = function() { return els.map(function(e){return e.html();})
    .join(""); };
  els.attr = function(k) { return els.length ? els[0].attr(k) : ""; };
  els.select = function(css) {
    var out = [];
    els.forEach(function(e) { e.select(css).forEach(function(x) {
      out.push(x.__d); }); });
    return __mkEls(out); };
  return els;
}
var org = { jsoup: { Jsoup: {
  parse: function(html) {
    var els = __mkEls(JSON.parse(__py_select(html || "", "")));
    return els.length ? els.get(0) : __mkEl(
      {tag: "root", html: html || "", text: "", attrs: {}});
  },
  connect: function(url) { throw new Error("Jsoup.connect不支持"); }
}}};
function __dummyFn() { return __dummy; }
var __dummy = new Proxy(__dummyFn, {
  get: function(t, k) {
    if (k === Symbol.toPrimitive) return function() { return ""; };
    if (k === "length") return 0;
    return __dummy; },
  apply: function() { return __dummy; },
  construct: function() { return __dummy; }
});
var Packages = new Proxy({}, { get: function(t, k) {
  if (k === "org") return org;
  return __dummy;
}});
var window = globalThis, self = globalThis;
var JavaImporter = function() { return __dummy; };
var importPackage = function() {}, importClass = function() {};
var navigator = { userAgent: __ua };
var document = { cookie: "", location: { href: "" },
  createElement: function() { return __dummy; },
  getElementById: function() { return null; },
  querySelector: function() { return null; },
  querySelectorAll: function() { return []; } };
var location = document.location;
var localStorage = { getItem: function() { return null; },
  setItem: function() {}, removeItem: function() {} };
function __mkResp(r) {
  return { body: function() { return r.body || ""; },
           headers: function() { return r.headers || {}; },
           header: function(n) {
             return (r.headers && r.headers[n]) || ""; },
           statusCode: function() { return r.status || 0; },
           url: function() { return r.url || ""; } };
}
var java = {
  ajax: function(url, headers) {
    return __py_ajax(String(url),
      headers ? JSON.stringify(headers) : ""); },
  connect: function(url, headers) {
    return __mkResp(JSON.parse(__py_connect(String(url), "GET", "",
      headers ? JSON.stringify(headers) : ""))); },
  get: function(k, headers) {
    if (typeof k === "string" && /^https?:/.test(k) &&
        headers !== undefined) {
      return __mkResp(JSON.parse(__py_connect(k, "GET", "",
        headers ? JSON.stringify(headers) : "")));
    }
    return __vars[k] || ""; },
  post: function(url, body, headers) {
    return __mkResp(JSON.parse(__py_connect(String(url), "POST",
      String(body || ""),
      headers ? JSON.stringify(headers) : ""))); },
  put: function(k, v) { __vars[k] = String(v); return String(v); },
  getString: function(rule, content) {
    return __py_get_string(String(rule),
      content === undefined ? String(result || "") : String(content),
      String(baseUrl || "")); },
  getStringList: function(rule, content) {
    return JSON.parse(__py_get_string_list(String(rule),
      content === undefined ? String(result || "") : String(content),
      String(baseUrl || ""))); },
  getElements: function(rule, content) {
    var html = content === undefined ? String(result || "")
      : String(content);
    return __mkEls(JSON.parse(__py_elements(html, String(rule)))); },
  setContent: function(c, b) { result = c; if (b) baseUrl = b; },
  refreshExplore: function() {},
  toast: function() {}, longToast: function() {},
  t2s: function(s) { return String(s); },
  s2t: function(s) { return String(s); },
  log: function() {},
  md5Encode: function(s) { return __py_md5(String(s)); },
  md5Encode16: function(s) { return __py_md5(String(s)).slice(8, 24); },
  digestHex: function(s, algo) {
    return __py_digest(String(s), String(algo || "MD5")); },
  base64Encode: function(s) { return __py_b64e(String(s)); },
  base64Decode: function(s) { return __py_b64d(String(s)); },
  base64DecodeToString: function(s) { return __py_b64d(String(s)); },
  base64DecodeToByteArray: function(s) {
    return JSON.parse(__py_b64bytes(String(s))); },
  hexDecodeToByteArray: function(s) {
    return JSON.parse(__py_hexbytes(String(s))); },
  hexEncodeToString: function(s) { return __py_hexe(String(s)); },
  hexDecodeToString: function(s) { return __py_hexd(String(s)); },
  encodeURI: function(s, enc) {
    // Legado语义：保留 / ? = & 等保留字符（同JS encodeURI）；
    // 带charset时按该编码百分号编码，保留字符同样不编码
    if (enc) return __py_encode_uri(String(s), String(enc));
    return encodeURI(String(s)); },
  encodeURIComponent: function(s, enc) {
    if (enc) return __py_encode_uri(String(s), String(enc));
    return encodeURIComponent(String(s)); },
  timeFormat: function(t, fmt) {
    return __py_time_format(String(t), String(fmt || "")); },
  timeFormatUTC: function(t, fmt) {
    return __py_time_format_utc(String(t), String(fmt || "")); },
  androidId: function() { return "0123456789abcdef"; },
  getWebViewUA: function() { return __ua; },
  createSymmetricCrypto: function(trans, key, iv) {
    return {
      encryptBase64: function(s) {
        return __py_aes("enc", String(trans), String(key),
          String(iv || ""), String(s)); },
      encryptHex: function(s) {
        return __py_aes("enchex", String(trans), String(key),
          String(iv || ""), String(s)); },
      decryptStr: function(s) {
        return __py_aes("dec", String(trans), String(key),
          String(iv || ""), String(s)); },
      decrypt: function(s) {
        return __py_aes("dec", String(trans), String(key),
          String(iv || ""), String(s)); }
    }; },
  aesBase64DecodeToString: function(s, key, trans, iv) {
    return __py_aes("dec", String(trans || "AES/CBC/PKCS5Padding"),
      String(key), String(iv || ""), String(s)); },
  startBrowser: function() {
    throw new Error("需手动浏览器操作，无法自动判定"); },
  startBrowserAwait: function() {
    throw new Error("需手动浏览器操作，无法自动判定"); },
  getVerificationCode: function() {
    throw new Error("需验证码，无法自动判定"); },
  getWebView: function() {
    throw new Error("需webView，无法自动判定"); },
  webView: function() {
    throw new Error("需webView，无法自动判定"); },
  importScript: function(url) { return __py_import(String(url)); },
  readFile: function() { return ""; },
  getCookie: function(url) { return __cookies[url] || ""; }
};
var cookie = {
  getCookie: function(url) { return __cookies[url] || ""; },
  setCookie: function(url, c) { __cookies[url] = c; },
  removeCookie: function(url) { delete __cookies[url]; }
};
var cache = {
  get: function(k) { return __cache[k] || ""; },
  put: function(k, v) { __cache[k] = String(v); },
  delete: function(k) { delete __cache[k]; },
  getFromMemory: function(k) { return __cache[k] || ""; },
  putMemory: function(k, v) { __cache[k] = String(v); }
};
"""


class JsEngine:
    """单书源的JS执行环境（QuickJS + java接口模拟）。"""

    def __init__(self, src, session=None, timeout=15):
        if not HAS_QUICKJS:
            raise RuntimeError("未安装quickjs")
        self.src = src
        self.session = session
        self.timeout = timeout
        self.base = _as_str(src.get("bookSourceUrl")).split("#")[0]
        self.headers = parse_headers(src)
        ctx = _quickjs.Context()
        ctx.set_memory_limit(256 * 1024 * 1024)
        self.ctx = ctx
        ctx.add_callable("__py_ajax", self._ajax)
        ctx.add_callable("__py_post", self._post)
        ctx.add_callable("__py_connect", self._connect)
        ctx.add_callable("__py_encode_uri", self._encode_uri)
        ctx.add_callable("__py_time_format_utc",
                         lambda t, fmt: self._time_format(t, fmt,
                                                          utc=True))
        ctx.add_callable("__py_b64bytes", lambda s: json.dumps(
            list(_b64.b64decode(s + "=" * (-len(s) % 4)))))
        ctx.add_callable("__py_hexbytes", lambda s: json.dumps(
            list(bytes.fromhex(s))))
        ctx.add_callable("__py_select", _elements_json)
        ctx.add_callable("__py_elements", self._elements)
        ctx.add_callable("__py_get_string", self._get_string)
        ctx.add_callable("__py_get_string_list",
                         self._get_string_list)
        ctx.add_callable("__py_md5",
                         lambda s: _hashlib.md5(
                             s.encode()).hexdigest())
        ctx.add_callable("__py_digest", self._digest)
        ctx.add_callable("__py_b64e", lambda s: _b64.b64encode(
            s.encode()).decode())
        ctx.add_callable("__py_b64d", self._b64d)
        ctx.add_callable("__py_hexe", lambda s: s.encode().hex())
        ctx.add_callable("__py_hexd",
                         lambda s: bytes.fromhex(s).decode(
                             "utf-8", "replace"))
        ctx.add_callable("__py_time_format", self._time_format)
        ctx.add_callable("__py_aes", self._aes)
        ctx.add_callable("__py_import", self._import_script)
        ctx.set("__ua", UA)
        ctx.eval(_JS_PRELUDE)
        ctx.eval(
            "var source = {key: %s, bookSourceUrl: %s, "
            "bookSourceName: %s, bookSourceComment: %s, "
            "getKey: function() { return %s; }, "
            "getVariable: function() { "
            "return __vars['__source_var'] || ''; }, "
            "putVariable: function(v) { __vars['__source_var'] = "
            "String(v); }, getLoginInfo: function() { return ''; }, "
            "getLoginInfoMap: function() { return {}; }, "
            "getLoginHeader: function() { return ''; }, "
            "putLoginHeader: function() {}, "
            "removeLoginHeader: function() {}};"
            % (json.dumps(self.base), json.dumps(self.base),
               json.dumps(_as_str(src.get("bookSourceName"))),
               json.dumps(_as_str(src.get("bookSourceComment"))),
               json.dumps(self.base)))
        self._load_js_lib()

    # -- python回调 --
    def _req_headers(self, headers_json=""):
        hdrs = dict(self.headers)
        if headers_json:
            try:
                extra = json.loads(headers_json)
                if isinstance(extra, dict):
                    hdrs.update({str(k): str(v)
                                 for k, v in extra.items()})
            except Exception:
                pass
        hdrs.setdefault("Referer", self.base)
        return hdrs

    def _ajax(self, url, headers_json=""):
        url = urljoin(self.base, url)
        try:
            _st, text, _f = fetch(url,
                                  headers=self._req_headers(
                                      headers_json),
                                  timeout=self.timeout,
                                  session=self.session)
        except Exception:
            return ""
        return text

    def _post(self, url, body, headers_json=""):
        url = urljoin(self.base, url)
        hdrs = self._req_headers(headers_json)
        hdrs.setdefault("Content-Type",
                        "application/x-www-form-urlencoded")
        try:
            _st, text, _f = fetch(url, "POST", body, hdrs,
                                  timeout=self.timeout,
                                  session=self.session)
        except Exception:
            return ""
        return text

    def _connect(self, url, method="GET", body="",
                 headers_json=""):
        """java.connect/get/post：返回含真实statusCode的JSON。"""
        url = urljoin(self.base, url)
        hdrs = self._req_headers(headers_json)
        if method == "POST":
            hdrs.setdefault("Content-Type",
                            "application/x-www-form-urlencoded")
        try:
            status, text, final = fetch(
                url, method, body if method == "POST" else None,
                hdrs, timeout=self.timeout, session=self.session)
        except Exception:
            return json.dumps({"status": 0, "body": "", "url": url,
                               "headers": {}})
        return json.dumps({"status": status, "body": text,
                           "url": final, "headers": {}},
                          ensure_ascii=False)

    @staticmethod
    def _encode_uri(s, enc):
        # 保留URI保留字符，只编码非ASCII/空格等（charset如gbk）
        codec = "gb18030" if str(enc).lower().startswith("gb") \
            else str(enc)
        try:
            raw = s.encode(codec)
        except (LookupError, UnicodeEncodeError):
            raw = s.encode("utf-8", "replace")
        safe = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz" \
            b"0123456789-_.!~*'();/?:@&=+$,#[]"
        return "".join(chr(b) if b in safe else "%%%02X" % b
                       for b in raw)

    def _elements(self, html, rule):
        if rule.strip().startswith("$"):
            try:
                items = jsonpath_list(json.loads(html),
                                      rule.split("##")[0])
                return json.dumps(
                    [{"tag": "json", "html": json.dumps(i,
                     ensure_ascii=False), "text": str(i), "attrs": {}}
                     for i in items], ensure_ascii=False)
            except Exception:
                return "[]"
        root = parse_dom(html or "")
        nodes = eval_elements(root, rule)
        return json.dumps(
            [{"tag": n.tag, "html": _node_html(n),
              "text": re.sub(r"\s+", " ", n.text()).strip(),
              "attrs": n.attrs} for n in nodes[:200]],
            ensure_ascii=False)

    def _get_string(self, rule, content, base_url):
        rule = rule.strip()
        # ##净化对JSON/Default/CSS/XPath规则都生效
        replace = None
        base_rule = rule
        if "##" in rule:
            parts = rule.split("##")
            base_rule = parts[0]
            if len(parts) >= 2 and parts[1]:
                replace = (parts[1],
                           parts[2] if len(parts) > 2 else "")
        if base_rule.startswith(("$", "@JSon", "@json", "@JSON")):
            try:
                items = jsonpath_list(json.loads(content), base_rule)
                val = "\n".join(str(x) for x in items)
            except Exception:
                return ""
        else:
            root = parse_dom(content or "")
            val = eval_string(root, base_rule,
                              base_url or self.base)
        if replace and val:
            val = _apply_replace(val, replace[0], replace[1])
        return val

    def _get_string_list(self, rule, content, base_url):
        rule = rule.strip()
        base_rule = rule.split("##")[0]
        if base_rule.startswith(("$", "@JSon", "@json", "@JSON")):
            try:
                items = jsonpath_list(json.loads(content), base_rule)
                return json.dumps([str(x) for x in items],
                                  ensure_ascii=False)
            except Exception:
                return "[]"
        root = parse_dom(content or "")
        nodes = eval_elements(root, base_rule)
        # 末尾属性段（或兜底段）逐元素取值
        tail = base_rule.rsplit("@", 1)[-1].strip() \
            if "@" in base_rule else "text"
        if not _ATTR_SEG.match(tail.split("||")[0]):
            tail = "text"
        vals = []
        for n in nodes:
            v = eval_string(n, tail, base_url or self.base)
            if v:
                vals.append(v)
        return json.dumps(vals, ensure_ascii=False)

    @staticmethod
    def _digest(s, algo):
        name = algo.lower().replace("-", "")
        h = _hashlib.new(name if name in _hashlib.algorithms_guaranteed
                         else "md5")
        h.update(s.encode())
        return h.hexdigest()

    @staticmethod
    def _b64d(s):
        try:
            return _b64.b64decode(s + "=" * (-len(s) % 4)).decode(
                "utf-8", "replace")
        except Exception:
            return ""

    @staticmethod
    def _time_format(t, fmt, utc=False):
        try:
            ts = int(float(t))
            if ts > 10 ** 12:
                ts //= 1000
            py_fmt = (fmt.replace("yyyy", "%Y").replace("MM", "%m")
                      .replace("dd", "%d").replace("HH", "%H")
                      .replace("mm", "%M").replace("ss", "%S")) \
                or "%Y-%m-%d %H:%M:%S"
            return time.strftime(
                py_fmt, time.gmtime(ts) if utc else time.localtime(ts))
        except Exception:
            return str(t)

    @staticmethod
    def _aes(mode, trans, key, iv, data):
        try:
            from Crypto.Cipher import AES
            from Crypto.Util.Padding import pad, unpad
        except ImportError:
            raise RuntimeError("AES需pycryptodome，未安装")
        if isinstance(key, (list, tuple)):
            kb = bytes(key)
        elif str(key).strip().startswith("["):
            try:
                kb = bytes(json.loads(key))
            except Exception:
                kb = str(key).encode()
        else:
            kb = str(key).encode()
        kb = kb[:32].ljust(16, b"\0")[:32]
        kb = kb[:16] if len(kb) not in (16, 24, 32) else kb
        if "ECB" in trans.upper():
            cipher = AES.new(kb, AES.MODE_ECB)
        else:
            ivb = (iv or key).encode()[:16].ljust(16, b"\0")
            cipher = AES.new(kb, AES.MODE_CBC, ivb)
        if mode.startswith("enc"):
            raw = cipher.encrypt(pad(data.encode(), 16))
            return raw.hex() if mode == "enchex" else \
                _b64.b64encode(raw).decode()
        raw = bytes.fromhex(data) if re.fullmatch(r"[0-9a-fA-F]+",
                                                  data or "") \
            and len(data) % 32 == 0 else _b64.b64decode(data)
        return unpad(cipher.decrypt(raw), 16).decode("utf-8", "replace")

    def _import_script(self, url):
        code = self._fetch_lib(url)
        self.ctx.eval(code)
        return ""

    def _fetch_lib(self, url):
        with _JS_LIB_LOCK:
            if url in _JS_LIB_CACHE:
                return _JS_LIB_CACHE[url]
        _st, text, _f = fetch(url, timeout=self.timeout,
                              session=self.session)
        with _JS_LIB_LOCK:
            _JS_LIB_CACHE[url] = text
        return text

    def _load_js_lib(self):
        lib = self.src.get("jsLib") or ""
        if not lib.strip():
            return
        codes = []
        if lib.strip().startswith("{"):
            try:
                mapping = json.loads(lib)
                for url in mapping.values():
                    if isinstance(url, str) and url.startswith("http"):
                        codes.append(self._fetch_lib(url))
            except Exception:
                codes.append(lib)
        else:
            codes.append(lib)
        for code in codes:
            try:
                self.ctx.eval(code)
            except Exception:
                pass    # jsLib部分失败不阻断，后续报错再判定

    # -- 执行 --
    def eval_js(self, code, result="", base_url="", key="", page=1):
        """执行JS规则，返回Python值（str/list/dict/None）。"""
        code = (code or "").strip()
        for pre in ("@js:", "<js>"):
            if code.startswith(pre):
                code = code[len(pre):]
        if code.endswith("</js>"):
            code = code[:-5]
        code = code.replace("{{key}}", key).replace("{{page}}",
                                                    str(page))
        self.ctx.set("key", key)
        self.ctx.set("page", page)
        self.ctx.set("baseUrl", base_url or self.base)
        if isinstance(result, str):
            self.ctx.set("result", result)
        else:
            self.ctx.set("__result_json",
                         json.dumps(result, ensure_ascii=False))
            self.ctx.eval("result = JSON.parse(__result_json);")
        self.ctx.eval("var __result_before = result;")
        # 直接eval能拿到最后一句表达式的值（Legado Rhino语义）；
        # 含return的代码会先抛SyntaxError（无副作用）再走函数包裹
        attempts = [
            code,
            "(function(){ return (%s); })()" % code,
            "(function(){ %s })()" % code,
        ]
        last_err = None
        for i, wrapped in enumerate(attempts):
            try:
                val = self.ctx.eval(wrapped)
            except Exception as e:
                last_err = e
                # 只有语法错误（整段未执行、无副作用）才换包裹方式重试；
                # 运行时抛错说明已执行过，重试会重复副作用（put/请求）
                if "SyntaxError" not in str(e) and \
                        "syntax" not in str(e).lower():
                    break
                continue
            if val is not None:
                return self._convert(val)
            # 无返回值时看 result 是否被改写
            try:
                cur = self.ctx.eval("result")
                before = self.ctx.eval("__result_before")
                if cur != before:
                    return self._convert(cur)
            except Exception:
                pass
            return None   # 已成功执行，无返回值就是无返回值
        raise RuntimeError(str(last_err)[:200])

    def _convert(self, val):
        if val is None or isinstance(val, (str, int, float, bool)):
            return val
        # QuickJS Object/Array -> JSON往返
        try:
            self.ctx.set("__tmp_val", val)
            text = self.ctx.eval(
                "JSON.stringify(__tmp_val === undefined ? null "
                ": __tmp_val)")
            return json.loads(text) if text else None
        except Exception:
            return str(val)


def _js_code_of(rule):
    """规则含JS时返回JS代码，否则None。"""
    r = (rule or "").strip()
    if r.startswith("@js:") or r.startswith("<js>"):
        return r
    if "@js:" in r or "<js>" in r:
        return r
    return None



def build_search_request(src, keyword, surl_override=None):
    """返回 (method,url,body,charset,headers) 或 None（JS源）。"""
    surl = _as_str(surl_override if surl_override is not None
                   else src.get("searchUrl")).strip()
    if not surl or "@js" in surl or "<js>" in surl or "webView" in surl:
        return None
    base = _as_str(src.get("bookSourceUrl")).split("#")[0]
    method, body, charset, headers = "GET", None, None, {}
    url_part = surl
    if ",{" in surl:
        url_part, _, opt = surl.partition(",{")
        try:
            o = json.loads("{" + opt)
            method = (o.get("method") or "GET").upper()
            body = o.get("body")
            charset = o.get("charset")
            if isinstance(o.get("headers"), dict):
                headers = {str(k).strip(): str(v).strip()
                           for k, v in o["headers"].items()
                           if "\n" not in str(v)}
            if o.get("webView"):
                return None
        except Exception:
            pass
    url = urljoin(base, url_part.strip())
    enc_key = quote(keyword)
    if charset and charset.lower().startswith("gb"):
        enc_key = quote(keyword.encode("gb18030"))
    url = url.replace("{{key}}", enc_key).replace("{{page}}", "1")
    url = re.sub(r"\{\{[^}]*\}\}", enc_key, url)
    if isinstance(body, dict):
        body = {k: str(v).replace("{{key}}", keyword)
                .replace("{{page}}", "1") for k, v in body.items()}
        body = re.sub(r"\{\{[^}]*\}\}", keyword,
                      urlencode(body, encoding="gb18030"
                                if charset and
                                charset.lower().startswith("gb")
                                else "utf-8"))
    elif body:
        body = str(body).replace("{{key}}", enc_key) \
            .replace("{{page}}", "1")
        body = re.sub(r"\{\{[^}]*\}\}", enc_key, body)
    if base:
        headers.setdefault("Referer", base)
    return method, url, body, charset, headers


def _probe_site(src, timeout):
    """JS源无法静态执行规则时，至少探站点是否可达。"""
    base = _as_str(src.get("bookSourceUrl")).split("#")[0]
    if not base.startswith("http"):
        return "unknown", "需JS判定（无站点地址可探）"
    try:
        status, _t, _f = fetch(base, headers=parse_headers(src),
                               timeout=min(timeout, 10))
    except Exception as e:
        why, _fatal, _swap = _fetch_error(e)
        return "fail", f"需JS判定，但站点不可达（{why}），疑似失效"
    if status in (403, 429, 503):
        return "fail", f"站点返回HTTP {status}（反爬）"
    if status >= 400:
        return "unknown", f"需JS判定，站点返回HTTP {status}，无法确认"
    return "unknown", "需JS判定，站点可达（规则含JS，静态检验" \
                      "无法执行，以轻悦时光实测为准）"


def _eval_template(engine, text, kw):
    """URL/header里混排 <js>..</js> 与 {{JS表达式}} 时逐段求值拼接。"""
    def sub_js(m):
        val = engine.eval_js(m.group(1), key=kw)
        return "" if val is None else str(val)
    out = re.sub(r"<js>(.*?)</js>", sub_js, text, flags=re.S)

    def sub_expr(m):
        expr = m.group(1).strip()
        if expr == "key":
            return "{{key}}"
        if expr == "page":
            return "{{page}}"
        val = engine.eval_js(expr, key=kw)
        return "" if val is None else str(val)
    return re.sub(r"\{\{(.*?)\}\}", sub_expr, out, flags=re.S)


def _eval_book_list_chain(engine, rule, text, final, kw):
    """bookList链式规则：<js>变换</js>静态规则 / 静态规则<js>变换</js>
    / $.data[*]@js:... 逐段应用。"""
    parts = re.split(r"(<js>.*?</js>|@js:.*$)", rule.strip(),
                     flags=re.S)
    cur_text, cur_items = text, None
    for part in parts:
        part = part.strip()
        if not part:
            continue
        if part.startswith(("<js>", "@js:")):
            val = engine.eval_js(
                part, result=cur_items if cur_items is not None
                else cur_text, base_url=final, key=kw)
            if isinstance(val, list):
                cur_items, cur_text = val, None
            elif isinstance(val, str):
                try:
                    parsed = json.loads(val)
                    if isinstance(parsed, list):
                        cur_items, cur_text = parsed, None
                        continue
                except Exception:
                    pass
                cur_text, cur_items = val, None
            elif val:
                cur_items, cur_text = [val], None
            else:
                cur_items, cur_text = [], None
        elif _is_json_rule(part):
            try:
                cur_items = jsonpath_list(
                    json.loads(cur_text or ""), part.split("##")[0])
            except Exception:
                cur_items = []
            cur_text = None
        else:
            nodes = eval_elements(parse_dom(cur_text or ""), part)
            cur_items = [re.sub(r"\s+", " ", n.text()).strip()
                         for n in nodes]
            cur_text = None
    return cur_items or []


def _js_headers(engine, src, kw):
    """header含@js时执行取请求头。"""
    h = src.get("header") or ""
    if isinstance(h, str) and ("@js:" in h or "<js>" in h
                               or "{{" in h):
        if h.strip().startswith(("@js:", "<js>")):
            val = engine.eval_js(h, key=kw)
        else:
            val = _eval_template(engine, h, kw)
        if isinstance(val, dict):
            return {str(k): str(v) for k, v in val.items()}
        if isinstance(val, str) and val.strip().startswith("{"):
            try:
                d = json.loads(val)
                return {str(k): str(v) for k, v in d.items()}
            except Exception:
                pass
        return {}
    return parse_headers(src)


def _source_needs_js(src):
    """检验是否需要 JS 引擎。子进程隔离判定与内层共用此函数，
    避免 {{java./source./cookie.}} 模板或 header JS 漏判后
    在主进程执行死循环 JS 卡死检验线程。"""
    rule = src.get("ruleSearch") or {}
    bl = rule.get("bookList") or "" if isinstance(rule, dict) else ""
    header_raw = src.get("header") or ""
    fields = [src.get("searchUrl") or "", bl,
              header_raw if isinstance(header_raw, str) else ""]
    for x in fields:
        if not isinstance(x, str):
            continue
        if "@js:" in x or "<js>" in x:
            return True
        if re.search(r"\{\{[^}]*(java\.|source\.|cookie\.)", x):
            return True
    return False


def _fetch_error(e):
    """请求异常分类：返回 (中文说明, 是否致命不再重试, 可否换协议重试)。
    DNS/SSL/地址无效/重定向循环换关键词/UA都不会好，直接判失效省时间。"""
    en = type(e).__name__
    msg = str(e)
    low = (en + " " + msg).lower()
    if "TooManyRedirects" in en or "too many redirects" in low:
        return "重定向过多/循环（站点跳转异常）", True, False
    if en in ("InvalidURL", "InvalidSchema", "MissingSchema",
              "URLRequired", "InvalidHeader") or \
            isinstance(e, ValueError) and "url" in low:
        return "搜索地址格式无效", True, False
    if "SSL" in en or "ssl" in low or "certificate" in low:
        return "SSL证书/协议错误", True, False
    if any(k in low for k in ("nameresolution", "name resolution",
                              "failed to resolve", "getaddrinfo",
                              "nodename nor servname",
                              "temporary failure in name")) or \
            msg.strip().lower() == "dns":
        return "域名解析失败（站点可能已关/域名失效）", True, False
    if "Timeout" in en or isinstance(e, TimeoutError):
        return "连接超时（站点无响应）", False, False
    if "Connection" in en or "connection" in low:
        return "连接失败（站点可能已关）", False, True
    if "ChunkedEncoding" in en or "incomplete" in low:
        return "响应中断（连接被重置）", False, False
    return f"请求异常（{en}）", False, False


_CAPTCHA_MARKS = ("验证码", "人机验证", "captcha", "滑动验证",
                  "请完成验证", "安全验证")


def _test_source_inner(src, timeout=15):
    """真实执行搜索并用规则取数。返回 (status, info, ms)。
    status: ok有效 / fail失效 / unknown无法判定（需登录/webView/JS渲染
    等，不等于失效；403/429/503/验证码按用户定义算fail）。
    多次尝试中只要有一次unknown，最终不被后续fail覆盖。"""
    t0 = time.time()

    def ms():
        return int((time.time() - t0) * 1000)

    rule = src.get("ruleSearch") or {}
    if not isinstance(rule, dict):
        rule = {}
    book_list_rule = _as_str(rule.get("bookList"))
    if not book_list_rule.strip():
        return "unknown", "无搜索列表规则，无法判定", 0
    surl = _as_str(src.get("searchUrl"))
    needs_js = _source_needs_js(src)
    engine = None
    session = requests.Session() if HAS_REQUESTS else None
    if needs_js:
        if not HAS_QUICKJS:
            st, info = _probe_site(src, timeout)
            return st, info + "（未安装quickjs，无法执行JS规则）", ms()
        try:
            engine = JsEngine(src, session=session, timeout=timeout)
        except Exception as e:
            return "unknown", f"JS引擎初始化失败: {e}"[:120], ms()
    kw0 = _as_str(rule.get("checkKeyWord")).strip()
    if not kw0 or any(c in kw0 for c in "/{}$@"):
        kw0 = "我的"
    keywords = [kw0] if kw0 != "我的" else ["我的", "斗破苍穹"]
    if _source_type(src) == 4:
        # 视频源页面大/接口慢：单次尝试、超时封顶8秒
        keywords = keywords[:1]
        timeout = min(timeout, 8)
        attempts = [(keywords[0], False)]
    else:
        # 尝试序列：换关键词 -> 最后桌面UA+先访首页拿cookie再搜
        attempts = [(k, False) for k in keywords] + \
            [(keywords[-1], True)]
    last_fail = None
    last_unknown = None
    swapped_scheme = None    # 换协议成功后后续尝试沿用

    def note(status, info):
        nonlocal last_fail, last_unknown
        if status == "unknown":
            last_unknown = (status, info, ms())
        else:
            last_fail = (status, info, ms())

    for kw, desktop_retry in attempts:
        # 构建搜索请求（JS searchUrl先执行）
        surl_override = None
        if engine is not None and ("@js:" in surl or "<js>" in surl
                                   or "{{" in surl):
            try:
                if surl.strip().startswith(("@js:", "<js>")) and \
                        "</js>" not in surl.strip()[:-6]:
                    val = engine.eval_js(surl, key=kw)
                elif "@js:" in surl or "<js>" in surl or \
                        re.search(r"\{\{[^}]*(java\.|source\.|"
                                  r"cookie\.)", surl):
                    val = _eval_template(engine, surl, kw)
                else:
                    val = None
            except Exception as e:
                return "unknown", f"searchUrl JS执行失败: {e}"[:160], ms()
            if isinstance(val, dict):
                surl_override = json.dumps(val, ensure_ascii=False)
            elif val:
                surl_override = str(val)
            elif "@js:" in surl or "<js>" in surl:
                return "unknown", "searchUrl JS未返回地址", ms()
            if surl_override and "webView" in surl_override:
                return "unknown", "搜索需webView，无法自动判定", ms()
        req = build_search_request(src, kw, surl_override)
        if req is None:
            st, info = _probe_site(src, timeout)
            return st, info, ms()
        method, url, body, charset, opt_headers = req
        if swapped_scheme and "://" in url:
            url = swapped_scheme + "://" + url.split("://", 1)[1]
        try:
            headers = _js_headers(engine, src, kw) \
                if engine is not None else parse_headers(src)
        except Exception as e:
            return "unknown", f"header JS执行失败: {e}"[:160], ms()
        headers.update(opt_headers)
        if desktop_retry:
            headers["User-Agent"] = DESKTOP_UA
            if engine is not None:
                engine.headers["User-Agent"] = DESKTOP_UA
            base = _as_str(src.get("bookSourceUrl")).split("#")[0]
            if base.startswith("http"):
                try:
                    fetch(base, headers=headers,
                          timeout=min(timeout, 10), session=session)
                except Exception:
                    pass
        if method == "POST":
            headers.setdefault("Content-Type",
                               "application/x-www-form-urlencoded")
        status = text = final = None
        # 连接失败可换http/https重试一次；超时/SSL/DNS不做无谓重试
        for _try in range(2):
            try:
                status, text, final = fetch(
                    url, method, body, headers, charset, timeout,
                    session=session, max_bytes=2 * 1024 * 1024)
                break
            except Exception as e:
                why, fatal, can_swap = _fetch_error(e)
                note("fail", f"请求失败：{why}")
                if fatal:
                    return last_fail
                if _try == 0 and can_swap and not swapped_scheme:
                    swapped = ("http://" + url[8:]) if \
                        url.startswith("https://") else \
                        ("https://" + url[7:]) if \
                        url.startswith("http://") else url
                    if swapped != url:
                        url = swapped
                        swapped_scheme = url.split("://")[0]
                        continue
                break
        if status is None:
            continue
        if status == 401:
            return "unknown", "HTTP 401（需登录，无法自动判定）", ms()
        if status in (403, 429, 503):
            note("fail", f"HTTP {status}（反爬拦截，搜索不可用）")
            continue
        if status >= 400:
            return "fail", f"HTTP {status}（搜索地址失效）", ms()
        text = text or ""
        captcha = any(mk in text for mk in _CAPTCHA_MARKS)
        login_page = "/login" in (final or "") or \
            any(mk in text for mk in ("请先登录", "请登录后",
                                      "登录后查看", "登录后搜索"))
        # 先试列表规则：结果页页脚含“验证码”字样不能误杀能命中的源；
        # 短JSON也先解析再判过短
        if engine is not None and ("@js:" in book_list_rule
                                   or "<js>" in book_list_rule):
            try:
                items = _eval_book_list_chain(
                    engine, book_list_rule, text, final, kw)
            except Exception as e:
                return "unknown", f"bookList JS执行失败: {e}"[:160], ms()
            if items:
                name = ""
                first = items[0]
                if isinstance(first, dict):
                    name = str(first.get("name")
                               or first.get("bookName") or "")
                return "ok", f"JS搜索返回{len(items)}条" + \
                    (f"，首条《{name[:20]}》" if name else ""), ms()
            if captcha:
                return "fail", "搜索页要求验证码（反爬）", ms()
            elif login_page:
                return "unknown", "搜索需登录，无法自动判定", ms()
            elif kw in text:
                note("unknown", "页面含关键词但JS列表未命中"
                                "（可能需登录/规则已变）")
            else:
                note("fail", "JS搜索无结果")
            continue
        if _is_json_rule(book_list_rule):
            try:
                data = json.loads(text)
            except Exception:
                if captcha:
                    return "fail", "搜索页要求验证码（反爬）", ms()
                return "unknown", "响应非JSON（可能需登录/JS），" \
                                  "无法判定", ms()
            items = jsonpath_list(data,
                                  book_list_rule.split("##")[0])
            if items:
                return "ok", f"搜索返回{len(items)}条", ms()
            note("fail", "JSON搜索无结果")
            continue
        root = parse_dom(text)
        items = eval_elements(root, book_list_rule)
        if items:
            name = eval_string(items[0], _as_str(rule.get("name")),
                               final)
            if name:
                return "ok", f"搜索返回{len(items)}条，首条" \
                             f"《{name[:20]}》（HTTP {status}）", ms()
            return "ok", f"搜索列表{len(items)}条（书名规则未取到）", ms()
        if captcha:
            return "fail", "搜索页要求验证码（反爬）", ms()
        elif login_page:
            return "unknown", "搜索需登录，无法自动判定", ms()
        elif len(text) < 50:
            note("fail", f"响应过短({len(text)}字)")
        elif kw in text:
            note("unknown", "页面含关键词但列表规则未命中"
                            "（可能需JS渲染/规则已变）")
        else:
            note("fail", "搜索无结果（列表规则未命中）")
    # unknown优先：某次尝试无法判定，不能被后续关键词的fail覆盖
    return last_unknown or last_fail or \
        ("unknown", "无法判定", ms())



def _test_source_child(src, timeout, q):
    try:
        q.put(_test_source_inner(src, timeout))
    except Exception as e:
        q.put(("unknown", f"检验异常: {e}"[:160], 0))


def test_source(src, timeout=15):
    """含JS的源放子进程执行：死循环JS超时杀进程，不卡死检验。
    （QuickJS时间限制与Python回调冲突，只能靠进程隔离。）"""
    if not _source_needs_js(src) or not HAS_QUICKJS:
        return _test_source_inner(src, timeout)
    import multiprocessing as mp
    t0 = time.time()
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    proc = ctx.Process(target=_test_source_child,
                       args=(src, timeout, q), daemon=True)
    proc.start()
    proc.join(timeout * 3 + 15)
    if proc.is_alive():
        proc.terminate()
        proc.join(5)
        return "unknown", "JS执行超时（疑似死循环/站点无响应）", \
            int((time.time() - t0) * 1000)
    try:
        return q.get_nowait()
    except Exception:
        return "unknown", "JS子进程无结果", \
            int((time.time() - t0) * 1000)


# ---------------- 书源自动制作 ----------------
def _rule_for(node, root):
    """给节点生成Default规则：id优先，其次class首个，其次tag。"""
    if node.attrs.get("id"):
        return f"id.{node.attrs['id']}"
    cls = node.classes()
    if cls:
        return f"class.{cls[0]}"
    return f"tag.{node.tag}"


def _find_search_form(root, base_url):
    best = None
    for form in root.iter_all():
        if form.tag != "form":
            continue
        inputs = [d for d in form.iter_all() if d.tag == "input"]
        key_input = None
        for inp in inputs:
            name = (inp.attrs.get("name") or "").lower()
            typ = (inp.attrs.get("type") or "text").lower()
            if typ in ("text", "search", "") and name and \
                    any(k in name for k in ("key", "search", "wd", "q",
                                            "s", "name", "word")):
                key_input = inp
                break
        if key_input is None:
            for inp in inputs:
                if (inp.attrs.get("type") or "text").lower() in \
                        ("text", "search") and inp.attrs.get("name"):
                    key_input = inp
                    break
        if key_input is None:
            continue
        action = form.attrs.get("action") or base_url
        method = (form.attrs.get("method") or "get").upper()
        hidden = {}
        for inp in inputs:
            if (inp.attrs.get("type") or "").lower() == "hidden" and \
                    inp.attrs.get("name"):
                hidden[inp.attrs["name"]] = inp.attrs.get("value", "")
        score = 2 if "search" in action.lower() else 1
        cand = (score, urljoin(base_url, action), method,
                key_input.attrs["name"], hidden)
        if best is None or cand[0] > best[0]:
            best = cand
    return best[1:] if best else None


def _repeated_items(root, min_count=3):
    """找重复结构候选：同父级下同tag+同class的兄弟组，内含链接。"""
    groups = {}
    for node in root.iter_all():
        if node.tag in ("root", "html", "body", "head", "script",
                        "style", "select", "nav"):
            continue
        kids = {}
        for c in node.children:
            if c.tag in ("script", "style"):
                continue
            key = (c.tag, c.classes()[0] if c.classes() else "")
            kids.setdefault(key, []).append(c)
        for (tag, cls), lst in kids.items():
            if len(lst) < min_count:
                continue
            with_link = [x for x in lst if any(
                d.tag == "a" and d.attrs.get("href") and
                len(d.text().strip()) >= 2 for d in x.iter_all())]
            if len(with_link) >= max(min_count, len(lst) * 0.6):
                groups[id(node)] = (node, tag, cls, with_link)
    return list(groups.values())


def _item_field_rule(item, keywords, attr="text"):
    for d in item.iter_all():
        hay = " ".join(d.classes()) + " " + (d.attrs.get("id") or "")
        if any(k in hay.lower() for k in keywords):
            return f"{_rule_for(d, item)}@{attr}"
    return ""




_LEXICON_CACHE = None


def category_lexicon():
    """从现有源库的发现页分类标题提取分类词库，提高识别率。
    出现>=3次的标题（去装饰符号）作为分类词。"""
    global _LEXICON_CACHE
    if _LEXICON_CACHE is not None:
        return _LEXICON_CACHE
    words = set()
    try:
        from collections import Counter
        cnt = Counter()
        lib = load_json_file(LIB_PATH, {})
        if isinstance(lib, list):
            lib = {"sources": lib}
        for src in lib.get("sources", []) \
                if isinstance(lib, dict) else []:
            if not isinstance(src, dict):
                continue
            raw = src.get("exploreUrl") or ""
            if not isinstance(raw, str):
                raw = json.dumps(raw, ensure_ascii=False)
            titles = []
            try:
                e = json.loads(raw)
                if isinstance(e, list):
                    titles = [x.get("title") or x.get("name") or ""
                              for x in e if isinstance(x, dict)]
            except Exception:
                titles = [ln.split("::")[0]
                          for ln in raw.splitlines() if "::" in ln]
            for t in titles:
                t = re.sub(r"[\s·•|/\\\-—_【】\[\]()（）:：]+", "",
                           str(t)).strip()
                if 2 <= len(t) <= 8:
                    cnt[t] += 1
        words = {t for t, n in cnt.items() if n >= 3}
    except Exception:
        pass
    _LEXICON_CACHE = words
    return words


def debug_source(src, keyword="我的", log=print, timeout=20):
    """本地调试源：搜索→详情→目录→正文 全链路，逐步输出结果。
    规则含JS时用QuickJS引擎执行搜索（同有效性检验）。"""
    name = _as_str(src.get("bookSourceName"))
    log(f"=== 调试书源：{name} ===")
    log(f"书源URL：{src.get('bookSourceUrl')}")
    # 1 搜索
    log(f"\n[搜索] 关键词：{keyword}")
    st, info, ms = test_source(
        {**src, "ruleSearch": {**(src.get("ruleSearch") or {}),
                               "checkKeyWord": keyword}}, timeout)
    log(f"搜索结果：{info}（{ms}ms）")
    book_url = ""
    req = build_search_request(src, keyword)
    if req:
        method, url, body, charset, headers = req
        log(f"搜索请求：{method} {url}")
        try:
            status, html, final = fetch(url, method, body, headers,
                                        charset, timeout)
            log(f"HTTP {status}，页面 {len(html)} 字符")
            root = parse_dom(html)
            rs = src.get("ruleSearch") or {}
            items = eval_elements(root, rs.get("bookList") or "")
            log(f"bookList 取到 {len(items)} 条")
            for it in items[:5]:
                log("  《%s》 %s" % (
                    eval_string(it, rs.get("name") or "", final)[:40],
                    eval_string(it, rs.get("bookUrl") or "",
                                final)[:80]))
            if items:
                book_url = eval_string(items[0],
                                       rs.get("bookUrl") or "", final)
        except Exception as e:
            log(f"搜索请求失败：{type(e).__name__} {e}")
    else:
        log("搜索含JS/webView，已用JS引擎检验（见上）")
    # 2 发现
    try:
        entries = json.loads(src.get("exploreUrl") or "[]")
    except Exception:
        entries = []
    if entries:
        log(f"\n[发现] {len(entries)} 个分类入口，测第一个："
            f"{entries[0].get('title')}")
        try:
            status, html, final = fetch(entries[0]["url"],
                                        timeout=timeout)
            root = parse_dom(html)
            re_ = src.get("ruleExplore") or {}
            items = eval_elements(root, re_.get("bookList") or "")
            log(f"HTTP {status}，bookList 取到 {len(items)} 条")
            if items:
                log("  首条《%s》" % eval_string(
                    items[0], re_.get("name") or "", final)[:40])
                if not book_url:
                    book_url = eval_string(
                        items[0], re_.get("bookUrl") or "", final)
        except Exception as e:
            log(f"发现请求失败：{type(e).__name__} {e}")
    if not book_url:
        log("\n未取到详情地址，调试结束")
        return
    # 3 详情+目录
    log(f"\n[详情] {book_url}")
    try:
        status, html, final = fetch(book_url, timeout=timeout)
        root = parse_dom(html)
        ri = src.get("ruleBookInfo") or {}
        for f in ("name", "author", "kind", "lastChapter"):
            if ri.get(f):
                log(f"  {f}：{eval_string(root, ri[f], final)[:60]}")
        toc_url = eval_string(root, ri["tocUrl"], final) \
            if ri.get("tocUrl") else ""
        if toc_url and toc_url != final:
            log(f"[目录页] {toc_url}")
            status, html, final = fetch(toc_url, timeout=timeout)
            root = parse_dom(html)
        rt = src.get("ruleToc") or {}
        toc = eval_elements(root, rt.get("chapterList") or "")
        log(f"[目录] chapterList 取到 {len(toc)} 条")
        chap_url = ""
        for it in toc[:5]:
            log("  %s %s" % (
                eval_string(it, rt.get("chapterName") or "",
                            final)[:40],
                eval_string(it, rt.get("chapterUrl") or "",
                            final)[:80]))
        if toc:
            # 视频取第一条，小说/漫画取第一章
            chap_url = eval_string(toc[0],
                                   rt.get("chapterUrl") or "", final)
    except Exception as e:
        log(f"详情/目录失败：{type(e).__name__} {e}")
        return
    if not chap_url:
        log("\n未取到章节地址，调试结束")
        return
    # 4 正文
    log(f"\n[正文] {chap_url}")
    try:
        status, html, final = fetch(chap_url, timeout=timeout)
        log(f"HTTP {status}，页面 {len(html)} 字符")
        rc = src.get("ruleContent") or {}
        rule = rc.get("content") or ""
        if "<js>" in rule or "@js" in rule:
            m = re.findall(r"https?://[^\s\"'<>\\]+\.m3u8"
                           r"[^\s\"'<>\\]*",
                           html.replace("\\/", "/"))
            log(f"正文规则含JS，页面m3u8候选 {len(m)} 个"
                + (f"：{m[0][:100]}" if m else ""))
        else:
            txt = eval_string(parse_dom(html), rule, final)
            log(f"content 取到 {len(txt)} 字：{txt[:200]}")
    except Exception as e:
        log(f"正文失败：{type(e).__name__} {e}")
    log("\n=== 调试完成 ===")


def _name_url_rules(first, links):
    """从列表项推导书名/详情地址规则，处理item本身是<a>的情况。"""
    links = sorted(links, key=lambda a: len(a.text().strip()),
                   reverse=True)
    ml = links[0] if links else first
    if first.tag == "a" and first.attrs.get("href"):
        url_rule = "href"
        # 书名在item内的li/span/div文本里
        for cand in ("tag.li@text", "tag.span@text", "tag.div@text",
                     "tag.p@text", "text"):
            if eval_string(first, cand, ""):
                return cand, url_rule, first
        return "text", url_rule, first
    if ml.classes():
        return (f"class.{ml.classes()[0]}@text",
                f"class.{ml.classes()[0]}@href", ml)
    idx = links.index(ml)
    return (f"tag.a.{idx}@text" if idx else "tag.a@text",
            f"tag.a.{idx}@href" if idx else "tag.a@href", ml)


_LAZY_ATTRS = ("data-original", "data-src", "data-lazy-src",
               "data-url", "data-echo")
_PLACEHOLDER = ("loading", "placeholder", "blank", "spacer",
                "transparent", "1x1", "default.gif", "grey.gif",
                "gray.gif")


def _img_best_attr(img):
    """一张图真正该取的属性：懒加载属性优先于占位src。"""
    for a in _LAZY_ATTRS:
        if img.attrs.get(a):
            return a
    src = img.attrs.get("src") or ""
    if src and not any(k in src.lower() for k in _PLACEHOLDER):
        return "src"
    if img.attrs.get("srcset"):
        return "srcset"
    return "src" if src else ""


def _cover_rule(item):
    """封面规则：懒加载封面取data-original/data-src而非占位src，
    整规则||备选（单张封面在app里备选语义正确）。"""
    img = next((d for d in item.iter_all() if d.tag == "img"), None)
    if img is None:
        return ""
    attr = _img_best_attr(img)
    if attr in _LAZY_ATTRS:
        return f"tag.img@{attr}||tag.img@src"
    return "tag.img@src" if img.attrs.get("src") or attr else ""


def _unique_rule(node, root, child_tag=None, want=None):
    """给容器生成能唯一定位（回放子元素数=want）的规则。
    裸div/同class多容器时加序号或祖先限定，避免tag.div重复命中。"""
    def count(rule):
        nodes = eval_elements(root, rule)
        if child_tag:
            return sum(1 for n in nodes
                       for d in n.iter_all()
                       if d.tag == child_tag and d is not n)
        return len(nodes)

    cands = []
    if node.attrs.get("id"):
        cands.append(f"id.{node.attrs['id']}")
    for cls in node.classes():
        cands.append(f"class.{cls}")
        same = [d for d in root.iter_all() if cls in d.classes()]
        if node in same and len(same) > 1:
            cands.append(f"class.{cls}.{same.index(node)}")
    # 祖先限定 + 本级tag序号
    anc = node.parent
    while anc is not None and anc.tag != "root":
        if anc.attrs.get("id") or anc.classes():
            anc_rules = [_rule_for(anc, root)]
            for cls in anc.classes():
                same = [d for d in root.iter_all()
                        if cls in d.classes()]
                if anc in same and len(same) > 1:
                    anc_rules.append(
                        f"class.{cls}.{same.index(anc)}")
            sibs = [d for d in anc.iter_all()
                    if d.tag == node.tag and d is not anc]
            for anc_rule in anc_rules:
                if node in sibs:
                    cands.append(f"{anc_rule}@tag.{node.tag}."
                                 f"{sibs.index(node)}")
                cands.append(f"{anc_rule}@tag.{node.tag}")
            break
        anc = anc.parent
    cands.append(f"tag.{node.tag}")
    if want is not None:
        for rule in cands:
            if count(rule) == want:
                return rule
    return cands[0]


# 视频正文JS：优先player_aaaa里的地址（避开页面广告m3u8），
# 处理 \/ \u0026 &amp; 转义与相对/协议相对路径，?url=代理取内层
_M3U8_JS = (
    "<js>var h=String(result).replace(/\\\\\\//g,'/')"
    ".replace(/\\\\u0026/gi,'&').replace(/\\\\u002f/gi,'/')"
    ".replace(/&amp;/gi,'&');"
    "function pick(t){var ms=t.match(/(?:https?:)?\\/\\/[^\\s\\\"'<>\\\\]+"
    "\\.m3u8[^\\s\\\"'<>\\\\]*/g)||[];var u='';"
    "for(var i=0;i<ms.length;i++){var mm=ms[i];"
    "var j=Math.max(mm.lastIndexOf('https://'),"
    "mm.lastIndexOf('http://'));"
    "if(j>0)mm=mm.substring(j);"
    "if(mm.indexOf('?url=')<0){u=mm;break;}u=mm;}"
    "if(!u){var rm=t.match(/[\\\"'=\\s(]((?:\\/|\\.\\/|\\.\\.\\/)?"
    "[\\w\\-\\.\\/]+\\.m3u8(?:\\?[^\\s\\\"'<>\\\\]*)?)/);"
    "if(rm)u=rm[1];}return u;}"
    "var u='';var pi=h.indexOf('player_aaaa');"
    "if(pi>=0)u=pick(h.substring(pi,pi+4000));"
    "if(!u)u=pick(h);"
    "if(u&&u.indexOf('//')==0){var pr='https:';"
    "try{if(typeof baseUrl!=='undefined'&&baseUrl)"
    "pr=String(baseUrl).split(':')[0]+':';}catch(e){}u=pr+u;}"
    "else if(u&&u.charAt(0)=='/'){try{"
    "if(typeof baseUrl!=='undefined'&&baseUrl){"
    "var bm=String(baseUrl).match(/^https?:\\/\\/[^\\/]+/);"
    "if(bm)u=bm[0]+u;}}catch(e){}}"
    "else if(u&&!/^https?:/.test(u)){try{"
    "if(typeof baseUrl!=='undefined'&&baseUrl){"
    "var bd=String(baseUrl).replace(/[^\\/]*$/,'');u=bd+u;}}"
    "catch(e){}}u</js>")


def _mixed_img_js(marker):
    """混合懒加载正文JS：逐图取data-original||data-src||src
    （整规则||备选在app里是整表备选，逐图兜底必须用JS）。
    marker为容器class/id，JS按标签深度截取容器HTML。"""
    return (
        "<js>var h=String(result);var marker=" + repr(marker) + ";"
        "if(marker){var i=h.indexOf(marker);"
        "if(i>=0){var st=h.lastIndexOf('<',i);"
        "var tm=h.substring(st).match(/^<([a-zA-Z]+)/);"
        "if(tm){var re=new RegExp('<\\\\/?'+tm[1]+'\\\\b[^>]*>','gi');"
        "re.lastIndex=st;var depth=0,m,end=h.length;"
        "while((m=re.exec(h))){"
        "if(m[0].charAt(1)=='/'){depth--;"
        "if(depth<=0){end=re.lastIndex;break;}}"
        "else if(!/\\/>$/.test(m[0]))depth++;}"
        "h=h.substring(st,end);}}}"
        "var tags=h.match(/<img[^>]*>/gi)||[];var out=[];"
        "for(var k=0;k<tags.length;k++){var t=tags[k];var u='';"
        "var attrs=['data-original','data-src','data-lazy-src',"
        "'src','srcset'];"
        "for(var a=0;a<attrs.length;a++){"
        "var mm=t.match(new RegExp(attrs[a]+'\\\\s*=\\\\s*"
        "[\\\"\\']([^\\\"\\']+)[\\\"\\']'));"
        "if(mm&&mm[1]){u=mm[1];"
        "if(attrs[a]=='src'&&/loading|placeholder|blank/.test(u))"
        "{u='';continue;}"
        "if(attrs[a]=='srcset')u=u.split(',')[0].trim().split(/\\s+/)[0];"
        "break;}}"
        "if(u&&!/logo|recommend/.test(u))"
        "out.push('<img src=\"'+u+'\">');}"
        "out.join('\\n')</js>")


def _hay_tokens(node):
    hay = (" ".join(node.classes()) + " " +
           (node.attrs.get("id") or "")).lower()
    return [t for t in re.split(r"[^a-z0-9]+", hay) if t]


def _img_is_decor(img):
    """头像/logo/图标等装饰图不算正文图（评论区头像墙防误判）。"""
    src = ""
    for a in _LAZY_ATTRS + ("src",):
        if img.attrs.get(a):
            src = img.attrs[a].lower()
            break
    toks = _hay_tokens(img)
    parent = img.parent
    if parent is not None:
        toks += _hay_tokens(parent)
    if any(t in ("avatar", "logo", "icon", "emoji", "face",
                 "qrcode", "banner") or t.startswith("avatar")
           for t in toks):
        return True
    if any(k in src for k in ("avatar", "/logo", "logo.", "emoji",
                              "qrcode", "/icon")):
        return True
    try:
        w = int(re.sub(r"\D", "", img.attrs.get("width") or ""))
        h = int(re.sub(r"\D", "", img.attrs.get("height") or ""))
        if 0 < w <= 80 and 0 < h <= 80:
            return True
    except ValueError:
        pass
    return False


def _comic_detect(c_root, comic_hint, force_type, toc_texts=()):
    """漫画站识别。返回 (是否漫画, 容器节点, 容器内正文图列表)。

    信号组合（单靠整页文字量会被长评论区冲掉）：
    - 密集图片容器：图>=4、容器文字/图<=80、图大多不被链接包裹
      （封面墙/缩略图墙的图几乎全在<a>里）、容器不是评论/推荐/
      导航等区块；
    - 强正文保护：有 content/chapter 类长文本容器（>=800字）且
      不在图片容器内时，密集容器单独不判漫画（小说+插图盒），
      除非目录多为第X话；
    - 旧规则保留：整页文字 < 图数*120（装饰图已排除）。
    """
    if force_type in (0, 4):
        return False, None, []   # 用户强制文本/视频，不套漫画规则
    imgs = [d for d in c_root.iter_all() if d.tag == "img"
            and _img_best_attr(d) and not _img_is_decor(d)]
    if not imgs:
        return False, None, []
    img_ids = {id(x) for x in imgs}
    # 选最小的足够密集容器：图多、非图后代少、文本少；
    # 评论/推荐/导航等容器硬排除（长评论区不再冒充正文容器）
    exclude = ("comment", "recommend", "related", "sidebar",
               "header", "footer", "nav", "navbar", "navigation",
               "menu", "rank", "avatar", "emoji", "hotlist")
    best, best_score, best_imgs = None, None, []
    for d in c_root.iter_all():
        if d.tag not in ("div", "section", "article", "main", "ul"):
            continue
        toks = _hay_tokens(d)
        if any(t in exclude or t.startswith(("comment",
                                             "recommend"))
               for t in toks):
            continue
        d_imgs = [x for x in d.iter_all()
                  if x.tag == "img" and id(x) in img_ids]
        if len(d_imgs) < min(3, len(imgs)):
            continue
        desc = sum(1 for _ in d.iter_all()) - 1
        bonus = 3 if any(k in toks for k in
                         ("content", "chapter", "comic", "pic",
                          "img", "reader", "photo", "page")) else 0
        score = (len(d_imgs) * 2 - (desc - len(d_imgs)) * 1.0
                 - len(d.text()) / 200 + bonus)
        if best_score is None or score > best_score or \
                (score == best_score and
                 len(d_imgs) < len(best_imgs)):
            best, best_score, best_imgs = d, score, d_imgs
    if best is None:
        best, best_imgs = c_root, imgs
    n = len(best_imgs)
    text_per = len(best.text()) / n if n else 999
    linked = 0
    for im in best_imgs:
        p = im.parent
        while p is not None and p is not best:
            if p.tag == "a" and p.attrs.get("href"):
                linked += 1
                break
            p = p.parent
    linked_ratio = linked / n if n else 1
    srcs = [im.attrs.get(_img_best_attr(im)) or ""
            for im in best_imgs]
    distinct = len(set(srcs)) / n if n else 0
    # 目录多为第X话是漫画强信号（小说多为第X章）
    hua = sum(1 for t in toc_texts
              if re.search(r"第.{1,8}话", t))
    hua_ratio = hua / len(toc_texts) if toc_texts else 0
    hua_strong = len(toc_texts) >= 5 and hua_ratio >= 0.6
    # 强正文容器（小说正文）：长文本且不在图片容器内
    strong_text = False
    for d in c_root.iter_all():
        if d.tag not in ("div", "article", "section"):
            continue
        toks = _hay_tokens(d)
        if any(k in toks for k in ("content", "chapter", "text",
                                   "article")) \
                and len(d.text()) >= 800 \
                and d is not best and best not in d.iter_all():
            strong_text = True
            break
    dense = (n >= 4 and text_per <= 80 and linked_ratio <= 0.34
             and distinct >= 0.8)
    dense_hua = (hua_strong and n >= 3 and text_per <= 80
                 and distinct >= 0.8)
    is_comic = bool(
        (len(imgs) >= 4 and (comic_hint or force_type == 2
                             or len(c_root.text()) < len(imgs) * 120)
         or (len(imgs) >= 3 and comic_hint)
         or (force_type == 2 and len(imgs) >= 2))
        or ((dense or dense_hua)
            and (not strong_text or hua_strong
                 or comic_hint or force_type == 2)))
    return is_comic, best, best_imgs


def generate_source(site_url, keyword="我的", log=lambda s: None,
                    timeout=20, force_type=None):
    """自动分析网站生成书源。返回 (source_dict, report_lines)。"""
    report = []
    if not re.match(r"https?://", site_url):
        site_url = "https://" + site_url
    log(f"抓取首页 {site_url}")
    _home = fetch(site_url, timeout=timeout)
    status, html, final = _home
    if status >= 400:
        raise RuntimeError(f"首页 HTTP {status}")
    root = parse_dom(html)
    # 站名
    site_name = ""
    for d in root.iter_all():
        if d.tag == "title":
            site_name = re.split(r"[-_|—]", d.text())[0].strip()
            break
    if not site_name:
        site_name = urlparse(final).netloc
    base = f"{urlparse(final).scheme}://{urlparse(final).netloc}"
    log(f"站名：{site_name}")
    # charset来源：HTTP头(fetch探测)或meta，任一声明gb*即按GBK处理
    _detected = getattr(_home, "charset", None) or ""
    charset = "gbk" if _detected.lower().startswith("gb") or \
        re.search(r"charset\s*=\s*[\"']?gb", html[:65536], re.I) \
        else None
    form = _find_search_form(root, final)
    if not form:
        raise RuntimeError("首页未找到搜索表单（可能是JS渲染或无搜索功能）")
    action, method, key_name, hidden = form
    log(f"搜索表单：{method} {action} 参数={key_name}")
    # 构建searchUrl；GBK站自测请求也按GB18030编码关键词，
    # 生成的searchUrl无论GET/POST都带charset选项（app据此编码）
    params = dict(hidden)
    params[key_name] = keyword
    param_enc = "gb18030" if charset else "utf-8"
    if method == "POST":
        body_tpl = urlencode({**hidden, key_name: "{{key}}"},
                             safe="{}", encoding=param_enc)
        opt = {"method": "POST", "body": body_tpl}
        if charset:
            opt["charset"] = charset
        search_url = action + "," + json.dumps(opt, ensure_ascii=False)
        req = (action, "POST", urlencode(params, encoding=param_enc),
               {"Content-Type": "application/x-www-form-urlencoded"})
    else:
        q = urlencode({**hidden, key_name: "{{key}}"}, safe="{}",
                      encoding=param_enc)
        sep = "&" if "?" in action else "?"
        search_url = action + sep + q
        if charset:
            search_url += "," + json.dumps({"charset": charset},
                                            ensure_ascii=False)
        req = (action + sep + urlencode(params, encoding=param_enc),)
    try:
        s_status, s_html, s_final = fetch(
            *req, charset=charset, timeout=timeout)
    except Exception as e:
        # 搜索接口超时/挂起：改用分类页推导（同验证码兜底）
        log(f"搜索请求失败（{type(e).__name__}），改用分类页推导")
        report.append("搜索接口无响应：规则由分类页推导")
        s_status, s_html, s_final = 200, "", final
        for d in root.iter_all():
            href = d.attrs.get("href") or ""
            if d.tag == "a" and any(k in href for k in
                                    ("/class/", "/sort", "/category",
                                     "/vod/type/")):
                s_status, s_html, s_final = fetch(
                    urljoin(final, href), charset=charset,
                    timeout=timeout)
                break
        if not s_html:
            raise
    if s_status >= 400:
        raise RuntimeError(f"搜索请求 HTTP {s_status}")
    s_root = parse_dom(s_html)
    # 搜索结果列表：重复结构里挑含关键词/链接文本最长的一组
    cands = _repeated_items(s_root)
    if not cands:
        # 搜索要验证码时（如苹果CMS安全验证）：改用分类页推导列表规则，
        # searchUrl保留表单地址，app内搜索可能需过验证
        captcha = "安全验证" in s_html or "mac_verify" in s_html \
            or "验证码" in s_html
        fallback = None
        for d in root.iter_all():
            if d.tag == "a" and d.attrs.get("href") and \
                    "/vod/type/" in d.attrs["href"]:
                fallback = urljoin(final, d.attrs["href"])
                break
        if captcha and fallback:
            log("搜索页需要验证码，改用分类页推导列表规则")
            report.append("搜索需验证码：规则由分类页推导，"
                          "app内搜索可能要过验证")
            _st, s_html, s_final = fetch(fallback, charset=charset,
                                         timeout=timeout)
            s_root = parse_dom(s_html)
            cands = _repeated_items(s_root)
        if not cands:
            raise RuntimeError(
                "搜索页需要验证码且无分类页可推导规则"
                if captcha else "搜索页未识别到书籍列表结构")
    def cand_score(c):
        node, tag, cls, items = c
        kw_hit = sum(1 for x in items if keyword in x.text())
        avg_len = sum(len(x.text()) for x in items) / len(items)
        return kw_hit * 100 + min(len(items), 30) + min(avg_len, 200) / 10
    cands.sort(key=cand_score, reverse=True)
    container, item_tag, item_cls, items = cands[0]
    cont_rule = _unique_rule(container, s_root, child_tag=item_tag,
                             want=len(items))
    if item_cls:
        book_list = f"{cont_rule}@class.{item_cls}"
    else:
        book_list = f"{cont_rule}@tag.{item_tag}"
    first = items[0]
    # 书名/链接：item内文本最长的链接
    links = [d for d in first.iter_all()
             if d.tag == "a" and d.attrs.get("href")]
    name_rule, url_rule, main_link = _name_url_rules(first, links)
    book_url = urljoin(s_final, main_link.attrs["href"])
    search_rules = {
        "bookList": book_list, "name": name_rule, "author":
        _item_field_rule(first, ("author", "writer")) + "##作者[:：]##"
        if _item_field_rule(first, ("author", "writer")) else "",
        "intro": _item_field_rule(first, ("intro", "desc", "summary")),
        "kind": _item_field_rule(first, ("kind", "category", "type")),
        "lastChapter": _item_field_rule(first, ("last", "new", "update")),
        "coverUrl": _cover_rule(first),
        "bookUrl": url_rule, "wordCount": "", "checkKeyWord": keyword,
    }
    # 自验证搜索
    v_items = eval_elements(s_root, book_list)
    v_name = eval_string(v_items[0], name_rule, s_final) if v_items else ""
    report.append(f"搜索验证：列表{len(v_items)}条，首条《{v_name}》")
    log(report[-1])
    # 详情页
    log(f"抓取详情 {book_url}")
    d_status, d_html, d_final = fetch(book_url, charset=charset,
                                      timeout=timeout)
    d_root = parse_dom(d_html)
    info_rules = {
        "name": _item_field_rule(d_root, ("bookname", "book-name",
                                          "title")) or "tag.h1@text",
        "author": (_item_field_rule(d_root, ("author", "writer")) +
                   "##作者[:：]##") if _item_field_rule(
                       d_root, ("author", "writer")) else "",
        "intro": _item_field_rule(d_root, ("intro", "desc", "summary",
                                           "book-intro")),
        "kind": _item_field_rule(d_root, ("kind", "category")),
        "lastChapter": _item_field_rule(d_root, ("last", "newest",
                                                 "update")),
        "coverUrl": "", "wordCount": "", "tocUrl": "",
    }
    # 目录链接或本页章节
    toc_url, toc_rule = "", ""
    # 目录链接优先于开始阅读（开始阅读是正文页，不是目录）
    for want in ("章节目录", "完整目录", "查看目录", "更多章节",
                 "目录", "开始阅读"):
        for d in d_root.iter_all():
            if d.tag == "a" and d.attrs.get("href") and \
                    want in d.text():
                toc_url = urljoin(d_final, d.attrs["href"])
                toc_rule = f"text.{d.text().strip()[:10]}@href"
                break
        if toc_url:
            break
    chapter_links = [d for d in d_root.iter_all()
                     if d.tag == "a" and re.search(
                         r"第.{1,8}[章节回卷话集]", d.text())]
    if toc_url and len(chapter_links) < 10:
        info_rules["tocUrl"] = toc_rule
        log(f"目录页分离：{toc_url}")
        t_status, t_html, t_final = fetch(toc_url, charset=charset,
                                          timeout=timeout)
        t_root = parse_dom(t_html)
    else:
        toc_url, t_root, t_final = d_final, d_root, d_final
        log("详情页含目录")
    # 目录规则
    toc_cands = _repeated_items(t_root, min_count=5)
    chapter_list, chapter_name, chapter_url = "", "tag.a@text", "tag.a@href"
    best_toc = None
    for node, tag, cls, lst in toc_cands:
        hits = sum(1 for x in lst if re.search(r"第.{1,8}[章节回卷话集]",
                                               x.text()))
        if hits >= 5 and (best_toc is None or hits > best_toc[0]):
            best_toc = (hits, node, tag, cls, lst)
    if best_toc is None:
        # 章节名不是第X章格式（如【书名】1-3）：按章节链接特征识别，
        # 取最后一个组（最新章节组在前、完整列表在后）
        for node, tag, cls, lst in _repeated_items(t_root, min_count=3):
            hrefs = []
            for x in lst:
                a_ = next((d for d in x.iter_all()
                           if d.tag == "a" and d.attrs.get("href")),
                          None)
                hrefs.append(a_.attrs["href"] if a_ else "")
            view_n = sum(1 for h in hrefs if re.search(
                r"/(view|read|chapter|play)/|read-|chapter|/play[-_]",
                h))
            if view_n >= 3 and len(set(hrefs)) == len(hrefs):
                best_toc = (view_n, node, tag, cls, lst)
    first_chapter_url = ""
    if best_toc:
        hits, node, tag, cls, lst = best_toc
        chapter_list = f"{_unique_rule(node, t_root, child_tag=tag, want=len(lst))}@" + \
            (f"class.{cls}" if cls else f"tag.{tag}")
        for x in lst:
            a = next((d for d in x.iter_all()
                      if d.tag == "a" and d.attrs.get("href")), None)
            if a and re.search(r"第.{1,8}[章节回卷话集]", a.text()):
                first_chapter_url = urljoin(t_final, a.attrs["href"])
                break
        if not first_chapter_url and lst:
            a = next((d for d in lst[0].iter_all()
                      if d.tag == "a" and d.attrs.get("href")), None)
            if a:
                first_chapter_url = urljoin(t_final, a.attrs["href"])
        # 同class容器多个（最新章节+完整列表）时用祖先class+序号定位
        v_all0 = eval_elements(t_root, chapter_list)
        if len(v_all0) > len(lst):
            anc = node.parent
            while anc is not None and not anc.classes():
                anc = anc.parent
            if anc is not None:
                anc_cls = anc.classes()[-1]
                same = [d for d in t_root.iter_all()
                        if anc_cls in d.classes()]
                if anc in same and len(same) > 1:
                    refined = (f"class.{anc_cls}.{same.index(anc)}@"
                               + chapter_list)
                    if len(eval_elements(t_root, refined)) == len(lst):
                        chapter_list = refined
        # 空条目过滤：混入无章节名的li时用:has收窄
        v_all = eval_elements(t_root, chapter_list)
        empty_n = sum(1 for x in v_all if not re.search(
            r"第.{1,8}[章节回卷话集]", x.text()))
        if empty_n:
            cont = _rule_for(node, t_root)
            cont_cls = cont.split("class.")[-1] if "class." in cont \
                else ""
            if cont_cls:
                # 章节链接共同特征（如 read-）收窄，排除空条目
                hrefs = []
                for x in lst:
                    if re.search(r"第.{1,8}[章节回卷话集]", x.text()):
                        a_ = next((d for d in x.iter_all()
                                   if d.tag == "a" and
                                   d.attrs.get("href")), None)
                        if a_:
                            hrefs.append(a_.attrs["href"])
                pat = ""
                if hrefs:
                    import os.path as _op
                    common = _op.commonprefix(hrefs)
                    pat = re.sub(r"\d+$", "",
                                 common.rsplit("/", 1)[-1])[:12]
                refined = (f'@css:.{cont_cls} {tag}:has(a[href*="{pat}"])'
                           if pat else
                           f"@css:.{cont_cls} {tag}:has(a)")
                v_ref = eval_elements(t_root, refined)
                v_old = eval_elements(t_root, chapter_list)
                if 0 < len(v_ref) < len(v_old):
                    chapter_list = refined
        # 章节顺序检测（阿拉伯数字+中文数字）
        cn = {"零": 0, "一": 1, "二": 2, "三": 3, "四": 4, "五": 5,
              "六": 6, "七": 7, "八": 8, "九": 9}
        def cn_num(t):
            if t.isdigit():
                return int(t)
            total, cur = 0, 0
            for ch in t:
                if ch in cn:
                    cur = cn[ch]
                elif ch == "十":
                    total += (cur or 1) * 10
                    cur = 0
                elif ch == "百":
                    total += (cur or 1) * 100
                    cur = 0
                elif ch == "千":
                    total += (cur or 1) * 1000
                    cur = 0
            return total + cur
        nums = []
        for x in lst:
            m = re.search(r"第([0-9零一二三四五六七八九十百千]+)"
                          r"[章节回卷话集]", x.text())
            if m:
                nums.append(cn_num(m.group(1)))
        if len(nums) >= 2 and nums[0] > nums[-1]:
            chapter_list = "-" + chapter_list
            report.append("目录为倒序，已加 - 前缀")
        v_toc = eval_elements(t_root, chapter_list)
        report.append(f"目录验证：{len(v_toc)}章")
        log(report[-1])
    else:
        report.append("目录未识别到章节列表，toc规则留空待手填")
        log(report[-1])
    # 正文
    content_rules = {"content": "", "nextContentUrl": "",
                     "replaceRegex": ""}
    c_root = None
    if first_chapter_url:
        log(f"抓取正文 {first_chapter_url}")
        c_status, c_html, c_final = fetch(first_chapter_url,
                                          charset=charset,
                                          timeout=timeout)
        c_root = parse_dom(c_html)
        best_node, best_len = None, 0
        for d in c_root.iter_all():
            if d.tag in ("div", "article", "section", "p"):
                hay = (" ".join(d.classes()) + " " +
                       (d.attrs.get("id") or "")).lower()
                txt_len = len(d.text())
                score = txt_len * (3 if any(
                    k in hay for k in ("content", "chapter", "text",
                                       "article")) else 1)
                if score > best_len and txt_len > 200:
                    best_node, best_len = d, score
        if best_node is not None:
            content_rules["content"] = \
                f"{_unique_rule(best_node, c_root, want=1)}@text"
            v_text = eval_string(c_root, content_rules["content"],
                                 c_final)
            report.append(f"正文验证：取到{len(v_text)}字")
            log(report[-1])
        for want in ("下一页", "下一话", "下一章", "下一节"):
            hit = next((d for d in c_root.iter_all()
                        if d.tag == "a" and want in d.text()), None)
            if hit is not None:
                content_rules["nextContentUrl"] = \
                    f"text.{want}@href"
                break
    # 漫画站识别：密集图片容器/站名含漫画/强制图片，详见
    # _comic_detect（长评论区不再冲掉整页文字量信号）
    source_type = 0
    if c_root is not None:
        comic_hint = any(k in (site_name + site_url).lower()
                         for k in ("漫画", "manhua", "comic"))
        toc_texts = [x.text() for x in lst] if best_toc else []
        is_comic, best, best_imgs = _comic_detect(
            c_root, comic_hint, force_type, toc_texts)
        if is_comic:
            source_type = 2
            cont_rule = _unique_rule(best, c_root, child_tag="img",
                                     want=len(best_imgs)) \
                if best is not c_root else ""
            attrs_used = [_img_best_attr(x) for x in best_imgs]
            uniq_attrs = sorted(set(attrs_used))
            if len(uniq_attrs) == 1 and uniq_attrs[0] != "srcset":
                attr = uniq_attrs[0]
                content = (f"{cont_rule}@tag.img@{attr}"
                           if cont_rule else f"tag.img@{attr}")
                # 自验证回放张数
                v_n = len(eval_elements(c_root, content))
                report.append(
                    f"识别为漫画站，章节页{len(best_imgs)}张图，"
                    f"正文规则取图片@{attr}，回放{v_n}张")
            else:
                # 混合懒加载/srcset：逐图兜底JS
                marker = best.attrs.get("id") or \
                    (best.classes()[0] if best.classes() else "")
                content = _mixed_img_js(marker)
                report.append(
                    f"识别为漫画站，章节页{len(best_imgs)}张图，"
                    f"混合懒加载属性{uniq_attrs}，正文用逐图兜底JS")
            content_rules = {
                "content": content,
                "nextContentUrl": content_rules.get(
                    "nextContentUrl", ""),
                "replaceRegex": ""}
            log(report[-1])
    # 视频站识别：详情页含m3u8/player_aaaa，或集数链接+/play/
    # （非MacCMS），或用户强制视频类型
    ep_links = [d for d in d_root.iter_all()
                if d.tag == "a" and d.attrs.get("href") and
                re.search(r"第.{1,8}集", d.text())]
    play_ep_links = [d for d in ep_links
                     if "/play/" in d.attrs["href"] or
                     "/vod/play/" in d.attrs["href"]]
    if source_type == 0 and force_type in (None, 4) and \
            (force_type == 4 or ".m3u8" in d_html or
                             "/vod/play/" in d_html or
                             "player_aaaa" in d_html or
                             len(play_ep_links) >= 3):
        source_type = 4
        # 目录：已有目录规则能取到>=3条集数就保留（不被立即播放污染），
        # 否则按集数链接的href特征生成
        toc_ok = False
        if chapter_list:
            try:
                toc_items = eval_elements(t_root, chapter_list)
                toc_ok = sum(1 for x in toc_items
                             if re.search(r"第.{1,8}[集章节话]",
                                          x.text())) >= 3
            except Exception:
                toc_ok = False
        if not toc_ok:
            pool = play_ep_links or ep_links or \
                [d for d in d_root.iter_all()
                 if d.tag == "a" and d.attrs.get("href") and
                 ("/vod/play/" in d.attrs["href"] or
                  "/play/" in d.attrs["href"])]
            if pool:
                pat = "/vod/play/" if any(
                    "/vod/play/" in d.attrs["href"] for d in pool) \
                    else "/play/"
                chapter_list = f'@css:a[href*="{pat}"]'
                chapter_name, chapter_url = "text", "href"
        content_rules = {"content": _M3U8_JS, "nextContentUrl": "",
                         "replaceRegex": ""}
        m = re.search(r"https?://[^\s\"'<>]+\.m3u8[^\s\"'<>]*",
                      d_html)
        report.append("识别为视频站，类型设为视频；"
                      + ("详情页含m3u8直链" if m else
                         "播放页提取m3u8"))
        log(report[-1])
    # 发现页：首页导航分类/排行链接，逐个验证能取到书籍列表
    explore_url, explore_rules = "", {"bookList": ""}
    try:
        nav, seen = [], set()
        skip_words = ("首页", "登录", "注册", "搜索", "书架", "收藏",
                      "排行说明", "客户端", "下载", "充值", "会员",
                      "阅读史", "历史记录", "APP", "app", "下页",
                      "上页", "末页", "首页页", "更多", "下一页",
                      "上一页")
        genre_words = ("分类", "排行", "完本", "全本", "连载", "玄幻",
                       "奇幻", "都市", "言情", "武侠", "仙侠", "科幻",
                       "历史", "军事", "游戏", "灵异", "女生", "男生",
                       "全部", "书库", "穿越", "重生", "修真", "都市",
                       "校园", "总裁", "耽美", "同人", "轻小说", "漫画",
                       "视频", "电影", "电视剧", "动漫", "综艺", "纪录",
                       "国产", "欧美", "日韩", "最新", "热门", "推荐",
                       "精品", "精选", "更新", "新书", "完结")
        href_words = ("sort", "category", "rank", "fenlei",
                      "paihang", "wanben", "lianzai", "class/",
                      "type/", "shuku", "book/", "list/", "vod/type",
                      "channel", "genre", "tag/", "/all/", "/all")

        def collect_links(page_root, page_url):
            from collections import Counter
            templates = Counter()
            for d in page_root.iter_all():
                if d.tag == "a" and d.attrs.get("href"):
                    h = urljoin(page_url, d.attrs["href"])
                    templates[re.sub(r"\d+", "#",
                                     urlparse(h).path)] += 1
            for d in page_root.iter_all():
                if d.tag != "a" or not d.attrs.get("href"):
                    continue
                title = re.sub(r"\s+", "", d.text().strip())
                href = urljoin(page_url, d.attrs["href"])
                if not (2 <= len(title) <= 12) or href in seen:
                    continue
                if urlparse(href).netloc != urlparse(final).netloc:
                    continue
                if any(k in title for k in skip_words):
                    continue
                if href.rstrip("/") == final.rstrip("/"):
                    continue
                if re.search(r"/(view|read|detail|book-\d|list/\d+"
                             r"\.html|book/\d|novel/[^/]+$|"
                             r"vod/detail)", href):
                    continue  # 详情/正文链接不是分类
                score = 0
                if any(k in href.lower() for k in href_words):
                    score += 2
                if any(k in title for k in genre_words):
                    score += 2
                # 源库分类词库命中（标题与词库完全一致或包含）
                lex = category_lexicon()
                if title in lex or any(
                        w in title for w in lex if len(w) >= 2):
                    score += 3
                tmpl = re.sub(r"\d+", "#", urlparse(href).path)
                if templates.get(tmpl, 0) >= 5 and \
                        "/novel" not in href and \
                        not re.search(r"/(view|read|detail)", href):
                    score += 3
                if score == 0:
                    continue
                seen.add(href)
                nav.append((score, title, href))
        collect_links(root, final)
        # 二级展开：书库/分类总页里通常有全部子分类
        hub = next((h for _s, t, h in sorted(nav, key=lambda x: -x[0])
                    if any(k in t for k in ("书库", "分类", "全部",
                                            "全本"))), None)
        if hub:
            try:
                _st, hub_html, hub_final = fetch(
                    hub, charset=charset, timeout=timeout)
                collect_links(parse_dom(hub_html), hub_final)
                log(f"发现页二级展开：{hub}")
            except Exception:
                pass
        if hub:
            # 书库/分类总页本身不是分类，不占发现名额
            nav = [x for x in nav
                   if x[2].rstrip("/") != hub.rstrip("/")]
        nav.sort(key=lambda x: -x[0])
        entries = []
        for _score, title, href in nav[:36]:
            if len(entries) >= 30:
                break
            try:
                e_status, e_html, e_final = fetch(
                    href, charset=charset, timeout=timeout)
                if e_status >= 400:
                    continue
                e_root = parse_dom(e_html)
                e_cands = _repeated_items(e_root)
                if not e_cands:
                    continue
                def e_score(c):
                    node, tag, cls, items = c
                    link_items = sum(1 for x in items if any(
                        a.tag == "a" and a.attrs.get("href")
                        for a in x.iter_all()))
                    avg = sum(len(x.text()) for x in items) / len(items)
                    detail = sum(1 for x in items if any(
                        a.tag == "a" and any(
                            k in (a.attrs.get("href") or "")
                            for k in ("detail", "book", "read",
                                      "novel", "vod", "chapter"))
                        for a in x.iter_all()))
                    return detail * 100 + link_items * 10 + \
                        min(avg, 200) / 10
                e_cands.sort(key=e_score, reverse=True)
                # 逐个候选试，取第一个像书籍列表的
                # （标签云/导航列表排前面时不整页放弃）
                picked = None
                for cand in e_cands[:6]:
                    _n, _t, _c, _items = cand
                    if len(_items) < 5:
                        continue
                    detail_n = sum(1 for x in _items if any(
                        a.tag == "a" and any(
                            k in (a.attrs.get("href") or "")
                            for k in ("detail", "book", "read",
                                      "chapter", "vod", "novel"))
                        for a in x.iter_all()))
                    avg_len = sum(len(x.text())
                                  for x in _items) / len(_items)
                    if detail_n == 0 and avg_len < 25:
                        continue
                    picked = cand
                    break
                if not picked:
                    continue
                node, tag, cls, items = picked
                entries.append({"title": title, "url": href})
                if not explore_rules.get("bookList"):
                    bl = f"{_unique_rule(node, e_root, child_tag=tag, want=len(items))}@" + \
                        (f"class.{cls}" if cls else f"tag.{tag}")
                    first = items[0]
                    links = [a for a in first.iter_all()
                             if a.tag == "a" and a.attrs.get("href")]
                    nr, ur, ml = _name_url_rules(first, links)
                    explore_rules = {
                        "bookList": bl, "name": nr,
                        "author": _item_field_rule(
                            first, ("author", "writer")),
                        "intro": _item_field_rule(
                            first, ("intro", "desc", "summary")),
                        "kind": _item_field_rule(
                            first, ("kind", "category", "type")),
                        "lastChapter": _item_field_rule(
                            first, ("last", "new", "update")),
                        "coverUrl": _cover_rule(first),
                        "bookUrl": ur, "wordCount": ""}
                    v = eval_elements(e_root, bl)
                    report.append(
                        f"发现验证：{title} 列表{len(v)}条")
                    log(report[-1])
            except Exception:
                continue
        if entries and explore_rules.get("bookList"):
            explore_url = json.dumps(entries, ensure_ascii=False)
            report.append(f"发现页：{len(entries)}个分类入口")
            log(report[-1])
        else:
            report.append("发现页：未识别到分类列表，留空")
            log(report[-1])
    except Exception as e:
        report.append(f"发现页生成失败：{e}")
        log(report[-1])
    if force_type is not None:
        source_type = force_type
        report.append(f"类型按选择设为{TYPE_TEXT.get(force_type)}")
        log(report[-1])
    source = {
        "bookSourceName": site_name,
        "bookSourceUrl": base,
        "bookSourceGroup": "自制书源",
        "bookSourceType": source_type,
        "bookSourceComment": "由阅读书源编辑器自动生成",
        "customOrder": 0, "enabled": True, "enabledCookieJar": True,
        "enabledExplore": bool(explore_url),
        "exploreUrl": explore_url,
        "respondTime": 180000, "weight": 0,
        "searchUrl": search_url,
        "ruleSearch": search_rules,
        "ruleExplore": explore_rules,
        "ruleBookInfo": info_rules,
        "ruleToc": {"chapterList": chapter_list,
                    "chapterName": chapter_name,
                    "chapterUrl": chapter_url, "nextTocUrl": ""},
        "ruleContent": content_rules,
    }
    return source, report


# ---------------- 圆角控件（与 IPTV管理 同款） ----------------
    r = min(r, (x2 - x1) / 2, (y2 - y1) / 2)
    pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
           x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2,
           x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
    return canvas.create_polygon(pts, smooth=True, splinesteps=24, **kw)


def draw_round_rect(canvas, x1, y1, x2, y2, r, **kw):
    """Canvas 圆角矩形（smooth 多边形，同 IPTV管理）。"""
    r = min(r, (x2 - x1) / 2, (y2 - y1) / 2)
    pts = [x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
           x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2,
           x1, y2, x1, y2 - r, x1, y1 + r, x1, y1]
    return canvas.create_polygon(pts, smooth=True, splinesteps=24, **kw)


def apply_dark_titlebar(window):
    """Windows 标题栏深色融合（DWM）：深色模式 + 标题栏色=顶栏色，
    保留系统最小化/最大化/关闭；非 Windows / 旧系统降级不报错。"""
    if sys.platform != "win32":
        return False
    try:
        import ctypes
        window.update_idletasks()
        hwnd = ctypes.windll.user32.GetParent(window.winfo_id()) \
            or window.winfo_id()
        dwm = ctypes.windll.dwmapi

        def set_attr(attr, value):
            v = ctypes.c_int(value)
            return dwm.DwmSetWindowAttribute(
                hwnd, attr, ctypes.byref(v), ctypes.sizeof(v))

        def colorref(hex_color):
            h = hex_color.lstrip("#")
            r, g, b = (int(h[i:i + 2], 16) for i in (0, 2, 4))
            return r | (g << 8) | (b << 16)  # COLORREF 为 BGR 序

        ok = set_attr(20, 1) == 0          # IMMERSIVE_DARK_MODE (Win10 20H1+/Win11)
        if not ok:
            set_attr(19, 1)                # 旧版 Win10 属性号
        set_attr(35, colorref(BG_HEAD))    # CAPTION_COLOR 标题栏底色
        set_attr(36, colorref(TEXT))       # TEXT_COLOR 标题文字
        set_attr(34, colorref(BORDER))     # BORDER_COLOR 窗口边框
        return True
    except Exception:
        return False


class RoundedScrollbar(tk.Canvas):
    """自绘圆角滚动条（图2样式）：轨道比背景稍亮，滑块蓝色圆角。
    接口兼容 tk.Scrollbar：command 回调 + set(first,last)。
    支持拖动滑块、点击轨道翻页、滚轮。"""

    def __init__(self, parent, orient="vertical", command=None, bg=BG):
        self.orient = orient
        self.command = command
        self._first, self._last = 0.0, 1.0
        self._drag = None
        self._hover = False
        thick = 14
        super().__init__(
            parent, width=thick if orient == "vertical" else 100,
            height=100 if orient == "vertical" else thick,
            bg=bg, highlightthickness=0, bd=0)
        self.bind("<Configure>", lambda e: self._draw())
        self.bind("<Button-1>", self._press)
        self.bind("<B1-Motion>", self._motion)
        self.bind("<ButtonRelease-1>", lambda e: setattr(self, "_drag", None))
        self.bind("<Enter>", lambda e: self._set_hover(True))
        self.bind("<Leave>", lambda e: self._set_hover(False))
        self.bind("<MouseWheel>", self._wheel)
        self.bind("<Button-4>", self._wheel)
        self.bind("<Button-5>", self._wheel)

    def set(self, first, last):
        try:
            self._first, self._last = float(first), float(last)
        except Exception:
            return
        self._draw()

    def _set_hover(self, on):
        self._hover = on
        self._draw()

    def _geom(self):
        w, h = max(self.winfo_width(), 1), max(self.winfo_height(), 1)
        length = h if self.orient == "vertical" else w
        span = max(0.0, min(1.0, self._last - self._first))
        thumb = max(28, int(length * span)) if span < 1 else length
        start = int((length - thumb) * (
            self._first / (1 - span) if span < 1 else 0))
        return w, h, length, thumb, start

    def _draw(self):
        self.delete("all")
        w, h, length, thumb, start = self._geom()
        # 轨道：圆角、比背景稍亮
        draw_round_rect(self, 1, 1, w - 1, h - 1, min(w, h) / 2 - 1,
                        fill=SCROLL_TRACK, outline="", width=0)
        if self._last - self._first >= 0.999:
            return
        fill = ACCENT_DARK if (self._hover or self._drag) else SCROLL_THUMB
        if self.orient == "vertical":
            draw_round_rect(self, 2, start + 2, w - 2, start + thumb - 2,
                            (w - 4) / 2, fill=fill, outline="", width=0)
        else:
            draw_round_rect(self, start + 2, 2, start + thumb - 2, h - 2,
                            (h - 4) / 2, fill=fill, outline="", width=0)

    def _pos(self, e):
        return e.y if self.orient == "vertical" else e.x

    def _press(self, e):
        if not self.command:
            return
        _w, _h, length, thumb, start = self._geom()
        pos = self._pos(e)
        if start <= pos <= start + thumb:
            self._drag = pos - start
        else:  # 点击轨道翻页
            self.command("scroll", 1 if pos > start + thumb else -1,
                         "pages")

    def _motion(self, e):
        if self._drag is None or not self.command:
            return
        _w, _h, length, thumb, _s = self._geom()
        if length <= thumb:
            return
        frac = (self._pos(e) - self._drag) / (length - thumb)
        span = self._last - self._first
        self.command("moveto", max(0.0, min(1 - span, frac * (1 - span))))

    def _wheel(self, e):
        if not self.command:
            return
        if getattr(e, "num", None) == 4:
            n = -3
        elif getattr(e, "num", None) == 5:
            n = 3
        else:
            n = int(-e.delta / 40) or (-1 if e.delta > 0 else 1)
        self.command("scroll", n, "units")


class DragGhost(tk.Toplevel):
    """拖拽幽灵：半透明置顶跟随鼠标（图标+文字，不放大不倾斜）。
    Windows/macOS 支持 -alpha；不支持时退化为不透明。"""

    def __init__(self, parent, w, h, draw):
        super().__init__(parent)
        self.overrideredirect(True)
        self.attributes("-topmost", True)
        try:
            self.attributes("-alpha", 0.72)
        except tk.TclError:
            pass
        cv = tk.Canvas(self, width=w, height=h, bg=BG,
                       highlightthickness=0, bd=0)
        cv.pack()
        draw(cv)
        self._gw, self._gh = w, h

    def move(self, x_root, y_root, dx=None, dy=None):
        dx = self._gw // 2 if dx is None else dx
        dy = self._gh // 2 if dy is None else dy
        self.geometry(f"+{int(x_root - dx)}+{int(y_root - dy)}")
        self.lift()


def ease_out(t):
    return 1 - (1 - t) ** 3


def _parent_bg(parent):
    try:
        return parent["bg"]
    except Exception:
        return BG


class RoundedButton(tk.Canvas):
    """圆角按钮（替代 tk.Button 的直角+白色 highlight 边框）。"""

    def __init__(self, parent, text, command=None, primary=False,
                 font_size=10, padx=16, height=34, radius=9):
        self._font = tkfont.Font(family=FONT, size=font_size,
                                 weight="bold" if primary else "normal")
        w = self._font.measure(text) + padx * 2
        super().__init__(parent, width=w, height=height,
                         bg=_parent_bg(parent), highlightthickness=0,
                         bd=0, cursor="hand2")
        self._text, self._command = text, command
        self._primary, self._radius = primary, radius
        self._bw, self._bh = w, height  # 注意:不能用 self._w(tk内部控件路径)
        self._rect = draw_round_rect(self, 1, 1, w - 1, height - 1, radius,
                                     fill="", outline="")
        self._label = self.create_text(w / 2, height / 2, text=text,
                                       font=self._font)
        self._paint()
        self.bind("<Enter>", lambda e: self._paint(hover=True))
        self.bind("<Leave>", lambda e: self._paint())
        self.bind("<Button-1>", lambda e: self._command and self._command())

    def _paint(self, hover=False):
        if self._primary:
            fill = ACCENT_DARK if hover else ACCENT
            outline, fg = fill, "white"
        else:
            fill = SEL_BG if hover else BG_CHIP
            outline = BORDER_HOVER if hover else BORDER
            fg = TEXT
        self.itemconfig(self._rect, fill=fill, outline=outline, width=1)
        self.itemconfig(self._label, fill=fg)

    def set_primary(self, on):
        self._primary = bool(on)
        self._paint()

    def config(self, **kw):
        if "text" in kw:
            self._text = kw.pop("text")
            self.itemconfig(self._label, text=self._text)
        if kw:
            return super().config(**kw)
    configure = config


class RoundedEntry(tk.Canvas):
    """圆角输入框外框 + 内嵌 Entry（无白色边框，聚焦时柔和蓝边）。"""

    def __init__(self, parent, width=30):
        w = int(width * 7.4) + 24
        h = 34
        super().__init__(parent, width=w, height=h, bg=_parent_bg(parent),
                         highlightthickness=0, bd=0)
        self._h = h
        self._rect = draw_round_rect(self, 1, 1, w - 1, h - 1, 9,
                                     fill=BG_INPUT, outline=BORDER, width=1)
        self._entry = tk.Entry(self, width=1, font=(FONT, 10),
                               bg=BG_INPUT, fg=TEXT,
                               insertbackground=TEXT, bd=0, relief="flat",
                               highlightthickness=0,
                               selectbackground=SEL_BG,
                               selectforeground=TEXT)
        self._win = self.create_window(12, h / 2, window=self._entry,
                                       anchor="w", width=w - 24, height=22)
        self._focused = False
        self._entry.bind("<FocusIn>", lambda e: self._set_focus(True))
        self._entry.bind("<FocusOut>", lambda e: self._set_focus(False))
        self.bind("<Configure>", self._on_configure)
        self.bind("<Button-1>", lambda e: self._entry.focus_set())

    def _set_focus(self, on):
        # 整个圆角外框高亮（四边），不只是右边
        self._focused = on
        self.itemconfig(self._rect,
                        outline=ACCENT if on else BORDER,
                        width=2 if on else 1)

    def _on_configure(self, e):
        if e.width > 4 and e.width != getattr(self, "_last_w", None):
            self._last_w = e.width
            tk.Canvas.delete(self, self._rect)
            foc = getattr(self, "_focused", False)
            self._rect = draw_round_rect(
                self, 1, 1, e.width - 1, self._h - 1, 9, fill=BG_INPUT,
                outline=ACCENT if foc else BORDER, width=2 if foc else 1)
            self.tag_lower(self._rect)
            self.itemconfigure(self._win, width=e.width - 24)

    def get(self):
        return self._entry.get()

    def insert(self, index, text):
        r = self._entry.insert(index, text)
        self._entry.xview_moveto(0)  # 防长文本插入后首字被遮
        return r

    def delete(self, first, last=None):
        return self._entry.delete(first, last)

    def bind(self, seq=None, func=None, add=None):
        # 键盘事件绑到内嵌 Entry（如搜索框 KeyRelease）
        if seq and ("Key" in seq or "Focus" in seq):
            return self._entry.bind(seq, func, add)
        return super().bind(seq, func, add)

    def focus_set(self):
        self._entry.focus_set()



class RoundedCombobox(tk.Canvas):
    """圆角下拉框：整框聚焦高亮，可选也可输入新值。"""

    def __init__(self, parent, values=(), width=30):
        w = int(width * 7.4) + 24
        h = 34
        super().__init__(parent, width=w, height=h, bg=_parent_bg(parent),
                         highlightthickness=0, bd=0)
        self._h = h
        self._focused = False
        self._rect = draw_round_rect(self, 1, 1, w - 1, h - 1, 9,
                                     fill=BG_INPUT, outline=BORDER, width=1)
        self._box = ttk.Combobox(self, width=1, values=list(values),
                                 style="Dark.TCombobox")
        self._win = self.create_window(12, h / 2, window=self._box,
                                       anchor="w", width=w - 24, height=24)
        self._box.bind("<FocusIn>", lambda e: self._set_focus(True))
        self._box.bind("<FocusOut>", lambda e: self._set_focus(False))
        self.bind("<Configure>", self._on_configure)

    def _set_focus(self, on):
        self._focused = on
        self.itemconfig(self._rect, outline=ACCENT if on else BORDER,
                        width=2 if on else 1)

    def _on_configure(self, e):
        if e.width > 4 and e.width != getattr(self, "_last_w", None):
            self._last_w = e.width
            tk.Canvas.delete(self, self._rect)
            self._rect = draw_round_rect(
                self, 1, 1, e.width - 1, self._h - 1, 9, fill=BG_INPUT,
                outline=ACCENT if self._focused else BORDER,
                width=2 if self._focused else 1)
            self.tag_lower(self._rect)
            self.itemconfigure(self._win, width=e.width - 24)

    def get(self):
        return self._box.get()

    def set(self, v):
        self._box.set(v)

    def insert(self, index, text):
        self._box.insert(index, text)

    def delete(self, first, last=None):
        self._box.delete(first, last)


class RoundedPanel(tk.Canvas):
    """圆角面板：Canvas 画圆角底+深色细边，内嵌 Frame 放子控件。"""

    def __init__(self, parent, fill=BG_PANEL, radius=14, padx=14, pady=10,
                 expand_inner=False):
        super().__init__(parent, bg=_parent_bg(parent),
                         highlightthickness=0, bd=0, height=10)
        self._fill, self._radius = fill, radius
        self._padx, self._pady = padx, pady
        self._expand = expand_inner
        self._rect = None
        self.inner = tk.Frame(self, bg=fill)
        self._win = self.create_window(padx, pady, window=self.inner,
                                       anchor="nw")
        self.inner.bind("<Configure>", self._on_inner)
        self.bind("<Configure>", self._on_configure)

    def _sync_height(self):
        if not self._expand:
            h = self.inner.winfo_reqheight() + self._pady * 2
            if h > self._pady * 2 and abs(h - self.winfo_height()) > 1:
                self.config(height=h)

    def _on_inner(self, e):
        self._sync_height()

    def _on_configure(self, e):
        if e.width <= 4 or e.height <= 4:
            return
        if self._rect is not None:
            tk.Canvas.delete(self, self._rect)
        self._rect = draw_round_rect(self, 1, 1, e.width - 1, e.height - 1,
                                     self._radius, fill=self._fill,
                                     outline=BORDER, width=1)
        self.tag_lower(self._rect)
        if self._expand:
            self.itemconfigure(self._win, width=e.width - self._padx * 2,
                               height=e.height - self._pady * 2)
        else:
            # 只定宽，高度由 inner 自然高度决定（height=0 会塌陷）
            self.itemconfigure(self._win, width=e.width - self._padx * 2)
            self.after_idle(self._sync_height)


class StatCard(tk.Canvas):
    """顶部统计圆角卡；command 非空时可点击筛选，active 高亮。"""

    def __init__(self, parent, title, fg, command=None):
        w, h = 112, 62
        super().__init__(parent, width=w, height=h, bg=_parent_bg(parent),
                         highlightthickness=0, bd=0,
                         cursor="hand2" if command else "")
        self._rect = draw_round_rect(self, 1, 1, w - 1, h - 1, 12,
                                     fill=BG_CARD, outline=BORDER, width=1)
        self._num = self.create_text(
            w / 2, 24, text="0", fill=fg,
            font=tkfont.Font(family=FONT, size=16, weight="bold"))
        self.create_text(w / 2, 47, text=title, fill=MUTED,
                         font=tkfont.Font(family=FONT, size=8))
        self._command = command
        self._active = False
        if command:
            self.bind("<Button-1>", lambda e: command())
            self.bind("<Enter>", lambda e: self._paint(hover=True))
            self.bind("<Leave>", lambda e: self._paint())

    def _paint(self, hover=False):
        self.itemconfig(
            self._rect,
            fill=SEL_BG if self._active else BG_CARD,
            outline=ACCENT if (self._active or hover) else BORDER,
            width=2 if self._active else 1)

    def set_active(self, on):
        self._active = bool(on)
        self._paint()

    def config(self, **kw):
        if "text" in kw:
            self.itemconfig(self._num, text=kw.pop("text"))
        if kw:
            return super().config(**kw)
    configure = config


CARD_W, CARD_H = 180, 152


class CardWall(tk.Frame):
    """台标墙：Canvas 圆角卡片网格 + 滚动 + 自适应列数。分批渲染。"""

    def __init__(self, parent, app, on_double, on_reorder=None,
                 on_drop_group=None):
        super().__init__(parent, bg=BG)
        self.app = app
        self.on_double = on_double
        self.on_reorder = on_reorder  # 回调(可见idx新顺序列表)
        self.on_drop_group = on_drop_group  # 回调(idx,x_root,y_root)->bool
        self._anim = {}       # idx -> after id
        self._pos = {}        # idx -> (x,y) 当前 place 坐标
        self._drag = None
        self.entries = []
        self.cards = {}            # idx -> {cv,rect,logo,badge}
        self.selected = set()
        self.cols = 0
        self._token = 0
        self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0, bd=0)
        self.vsb = RoundedScrollbar(self, orient="vertical",
                                    command=self.canvas.yview, bg=BG)
        self.canvas.configure(yscrollcommand=self.vsb.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.vsb.pack(side="right", fill="y")
        self.inner = tk.Frame(self.canvas, bg=BG)
        self._win = self.canvas.create_window((0, 0), window=self.inner,
                                              anchor="nw")
        self.inner.bind("<Configure>", lambda e: self.canvas.configure(
            scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", self._on_resize)
        for w in (self.canvas, self.inner):
            w.bind("<MouseWheel>", self._wheel)
            w.bind("<Button-4>", self._wheel)
            w.bind("<Button-5>", self._wheel)

    def _wheel(self, e):
        if getattr(e, "num", None) == 4:
            self.canvas.yview_scroll(-3, "units")
        elif getattr(e, "num", None) == 5:
            self.canvas.yview_scroll(3, "units")
        else:
            self.canvas.yview_scroll(int(-e.delta / 40) or
                                     (-1 if e.delta > 0 else 1), "units")

    def _on_resize(self, e):
        self.canvas.itemconfigure(self._win, width=e.width)
        cols = max(1, (e.width - 8) // (CARD_W + 12))
        if cols != self.cols:
            self.cols = cols
            self._relayout()

    def render(self, entries):
        self.entries = entries
        self._token += 1
        token = self._token
        for c in self.cards.values():
            c["cv"].destroy()
        self.cards = {}
        self.canvas.yview_moveto(0)
        self._render_chunk(token, 0)

    def _render_chunk(self, token, start):
        if token != self._token:
            return
        end = min(len(self.entries), start + 90)
        for pos in range(start, end):
            self._make_card(self.entries[pos])
        self._relayout()
        if end < len(self.entries):
            self.after(1, lambda: self._render_chunk(token, end))

    def _slot_xy(self, pos):
        return (6 + (pos % self.cols) * (CARD_W + 12),
                6 + (pos // self.cols) * (CARD_H + 12))

    def _relayout(self, skip_idx=None, gap_pos=None, animate=False):
        if not self.cols:
            w = self.canvas.winfo_width()
            self.cols = max(1, (w - 8) // (CARD_W + 12)) if w > 50 else 6
        pos = 0
        for ent in self.entries:
            if ent["idx"] == skip_idx:
                continue
            if gap_pos is not None and pos == gap_pos:
                pos += 1
            x, y = self._slot_xy(pos)
            pos += 1
            card = self.cards.get(ent["idx"])
            if card is None:
                continue
            if animate:
                self._slide(ent["idx"], x, y)
            else:
                card["cv"].place(x=x, y=y)
                self._pos[ent["idx"]] = (x, y)
        rows = (pos + self.cols - 1) // self.cols if pos else 0
        self.inner.configure(
            width=self.cols * (CARD_W + 12) + 6,
            height=max(1, rows * (CARD_H + 12) + 6))
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _slide(self, idx, tx, ty, dur=180):
        """卡片滑动让位动画（只动可见区，约180ms缓动）。"""
        card = self.cards.get(idx)
        if card is None:
            return
        sx, sy = self._pos.get(idx, (tx, ty))
        if (sx, sy) == (tx, ty):
            return
        # 只动画视口附近卡片，远处直接落位（694张不卡）
        top = self.canvas.canvasy(0) - CARD_H * 2
        bot = self.canvas.canvasy(self.canvas.winfo_height()) + CARD_H * 2
        if not (top <= sy <= bot or top <= ty <= bot):
            card["cv"].place(x=tx, y=ty)
            self._pos[idx] = (tx, ty)
            return
        old = self._anim.pop(idx, None)
        if old:
            self.after_cancel(old)
        steps = 12

        def frame(i=0):
            if not card["cv"].winfo_exists():
                return
            i += 1
            t = ease_out(i / steps)
            x, y = sx + (tx - sx) * t, sy + (ty - sy) * t
            card["cv"].place(x=x, y=y)
            self._pos[idx] = (x, y)
            if i < steps:
                self._anim[idx] = self.after(dur // steps, frame, i)
            else:
                self._pos[idx] = (tx, ty)
                self._anim.pop(idx, None)
        frame()

    def _make_card(self, ent):
        idx = ent["idx"]
        cv = tk.Canvas(self.inner, width=CARD_W, height=CARD_H, bg=BG,
                       highlightthickness=0, bd=0, cursor="hand2")
        rect = draw_round_rect(cv, 1, 1, CARD_W - 1, CARD_H - 1, 14,
                               fill=BG_CARD, outline=BORDER, width=1)
        # 台标区深蓝灰底（对齐空间）：比卡片稍亮，台标等比居中
        logo_rect = draw_round_rect(cv, 12, 10, CARD_W - 12, 86, 10,
                                    fill=LOGO_BG, outline="", width=0)
        img = self.app.logo_image(ent.get("logo", ""), ent["name"], 132, 66)
        if img:
            logo_item = cv.create_image(CARD_W / 2, 48, image=img)
            cv._img = img  # 防 GC
        else:
            logo_item = cv.create_text(
                CARD_W / 2, 48, text=(ent["name"][:1] or "?"), fill=MUTED,
                font=tkfont.Font(family=FONT, size=26, weight="bold"))
        name = ent["name"] if len(ent["name"]) <= 14 else ent["name"][:13] + "…"
        cv.create_text(CARD_W / 2, 102, text=name, fill=TEXT,
                       font=tkfont.Font(family=FONT, size=10, weight="bold"))
        sub = ent.get("sub") or ent.get("group", "")
        cv.create_text(CARD_W / 2, 122, text=sub, fill=MUTED,
                       font=tkfont.Font(family=FONT, size=8))
        badge_item = cv.create_text(
            CARD_W / 2, 140, text=ent.get("badge", ""),
            fill=ent.get("badge_fg", MUTED),
            font=tkfont.Font(family=FONT, size=8, weight="bold"))
        cv.bind("<Button-1>", lambda e, i=idx: self._press(e, i))
        cv.bind("<B1-Motion>", self._drag_motion)
        cv.bind("<ButtonRelease-1>", self._drag_release)
        cv.bind("<Double-Button-1>", lambda e, i=idx: self.on_double(i))
        cv.bind("<MouseWheel>", self._wheel)
        cv.bind("<Button-4>", self._wheel)
        cv.bind("<Button-5>", self._wheel)
        cv.bind("<Enter>", lambda e, i=idx: self._hover(i, True))
        cv.bind("<Leave>", lambda e, i=idx: self._hover(i, False))
        self.cards[idx] = {"cv": cv, "rect": rect, "logo": logo_item,
                           "logo_rect": logo_rect, "badge": badge_item}
        self._paint_card(idx)

    def _paint_card(self, idx, hover=False):
        card = self.cards.get(idx)
        if card is None:
            return
        sel = idx in self.selected
        # 悬停整卡高亮：卡片底+台标区整体提亮，边框同步（非局部）
        card["cv"].itemconfig(
            card["rect"],
            fill=BG_CARD_HOVER if (hover or sel) else BG_CARD,
            outline=ACCENT if sel else (BORDER_HOVER if hover else BORDER),
            width=2 if sel else 1)
        if card.get("logo_rect") is not None:
            card["cv"].itemconfig(
                card["logo_rect"],
                fill=LOGO_BG_HOVER if (hover or sel) else LOGO_BG)

    def _hover(self, idx, on):
        self._paint_card(idx, hover=on)

    def _click(self, e, idx):
        if e.state & 0x0004:  # Ctrl 多选
            self.selected.symmetric_difference_update({idx})
        else:
            self.selected = {idx}
        self._paint_selection()

    def _press(self, e, idx):
        self._click(e, idx)
        card = self.cards.get(idx)
        self._drag = {"idx": idx, "x": e.x_root, "y": e.y_root,
                      "active": False,
                      "order": [x["idx"] for x in self.entries],
                      "target": None, "ghost": None,
                      "dx": e.x, "dy": e.y}

    def _make_ghost(self, ent):
        def draw(cv):
            draw_round_rect(cv, 1, 1, CARD_W - 1, CARD_H - 1, 14,
                            fill=BG_CARD, outline=ACCENT, width=2)
            draw_round_rect(cv, 12, 10, CARD_W - 12, 86, 10,
                            fill=LOGO_BG, outline="", width=0)
            img = self.app.logo_image(ent.get("logo", ""), ent["name"],
                                      132, 66)
            if img:
                cv.create_image(CARD_W / 2, 48, image=img)
                cv._img = img
            else:
                cv.create_text(CARD_W / 2, 48,
                               text=(ent["name"][:1] or "?"), fill=MUTED,
                               font=tkfont.Font(family=FONT, size=26,
                                                weight="bold"))
            name = ent["name"] if len(ent["name"]) <= 14 \
                else ent["name"][:13] + "…"
            cv.create_text(CARD_W / 2, 102, text=name, fill=TEXT,
                           font=tkfont.Font(family=FONT, size=10,
                                            weight="bold"))
            cv.create_text(CARD_W / 2, 122,
                           text=ent.get("sub") or ent.get("group", ""),
                           fill=MUTED,
                           font=tkfont.Font(family=FONT, size=8))
        return DragGhost(self, CARD_W, CARD_H, draw)

    def _drag_motion(self, e):
        d = self._drag
        if not d or not self.on_reorder or not self.cols:
            return
        if not d["active"]:
            if abs(e.x_root - d["x"]) + abs(e.y_root - d["y"]) < 8:
                return
            d["active"] = True
            ent = next(x for x in self.entries if x["idx"] == d["idx"])
            d["ghost"] = self._make_ghost(ent)
            card = self.cards.get(d["idx"])
            if card:
                card["cv"].place_forget()  # 原位不留占位，网格立即合拢
            d["target"] = d["order"].index(d["idx"])
            self._relayout(skip_idx=d["idx"], gap_pos=d["target"],
                           animate=True)
        d["ghost"].move(e.x_root, e.y_root, d["dx"], d["dy"])
        # 实时落点：指针所在格，其他卡滑动让位留空隙
        ix = e.x_root - self.inner.winfo_rootx()
        iy = e.y_root - self.inner.winfo_rooty()
        col = max(0, min(self.cols - 1, int(ix // (CARD_W + 12))))
        row = max(0, int(iy // (CARD_H + 12)))
        target = max(0, min(len(d["order"]) - 1, row * self.cols + col))
        if target != d["target"]:
            d["target"] = target
            self._relayout(skip_idx=d["idx"], gap_pos=target,
                           animate=True)

    def _drag_release(self, e):
        d, self._drag = self._drag, None
        if not d or not d.get("active"):
            return
        if d.get("ghost"):
            d["ghost"].destroy()
        # 跨组：松手在分组 chip 上则改分组
        if self.on_drop_group and \
                self.on_drop_group(d["idx"], e.x_root, e.y_root):
            return
        order = [x for x in d["order"] if x != d["idx"]]
        order.insert(d["target"], d["idx"])
        by_idx = {x["idx"]: x for x in self.entries}
        self.entries = [by_idx[i] for i in order]
        self._relayout(animate=True)
        if self.on_reorder:
            self.on_reorder(order)
        self._paint_selection()

    def _paint_selection(self):
        for idx in self.cards:
            self._paint_card(idx)

    def set_selected(self, idxs):
        self.selected = set(idxs)
        self._paint_selection()

    def update_logo(self, logo):
        """图标下载完成后刷新用到该 logo 的卡片（不整墙重渲染）。"""
        for ent in self.entries:
            if ent.get("logo") != logo:
                continue
            card = self.cards.get(ent["idx"])
            if card is None:
                continue
            img = self.app.logo_image(logo, ent["name"], 132, 66)
            if img:
                cv = card["cv"]
                cv.delete(card["logo"])
                card["logo"] = cv.create_image(CARD_W / 2, 48, image=img)
                cv._img = img

    def update_badge(self, idx, badge, fg):
        ent = next((x for x in self.entries if x["idx"] == idx), None)
        if ent is not None:
            ent["badge"], ent["badge_fg"] = badge, fg
        card = self.cards.get(idx)
        if card is not None:
            card["cv"].itemconfig(card["badge"], text=badge, fill=fg)


class ChipRow(tk.Frame):
    """横向滚动的分组筛选圆角 chips。
    分组管理：＋新增、双击改名、右键删除/改名、拖拽排序
    （「全部分组」固定首位不可改）。回调均可空。"""

    def __init__(self, parent, on_pick, on_add=None, on_rename=None,
                 on_delete=None, on_reorder=None, on_merge=None):
        super().__init__(parent, bg=BG_PANEL)
        self.on_pick = on_pick
        self.on_add, self.on_rename = on_add, on_rename
        self.on_delete, self.on_reorder = on_delete, on_reorder
        self.on_merge = on_merge
        self.groups = []
        self._chip_drag = None
        self.value = "全部分组"
        self.buttons = {}
        self.canvas = tk.Canvas(self, bg=BG_PANEL, height=36,
                                highlightthickness=0, bd=0)
        self.canvas.pack(fill="x", expand=True)
        self.inner = tk.Frame(self.canvas, bg=BG_PANEL)
        self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>", lambda e: self.canvas.configure(
            scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<MouseWheel>", lambda e: self.canvas.xview_scroll(
            int(-e.delta / 40) or (-1 if e.delta > 0 else 1), "units"))

    def set_groups(self, groups):
        self.groups = list(groups)
        for b in self.buttons.values():
            b.destroy()
        self.buttons = {}
        if self.value not in groups:
            self.value = "全部分组"
        for g in groups:
            b = self._make_chip(g)
            b.pack(side="left", padx=3, pady=4)
            self.buttons[g] = b
        if self.on_add:
            b = self._make_chip("＋ 分组", add=True)
            b.pack(side="left", padx=3, pady=4)
            self.buttons["__add__"] = b
        self._paint()

    def _make_chip(self, g, add=False):
        f = tkfont.Font(family=FONT, size=9)
        w = f.measure(g) + 28
        h = 28
        cv = tk.Canvas(self.inner, width=w, height=h, bg=BG_PANEL,
                       highlightthickness=0, bd=0, cursor="hand2")
        cv._rect = draw_round_rect(cv, 1, 1, w - 1, h - 1, 14,
                                   fill=BG_CHIP, outline=BORDER, width=1)
        cv._label = cv.create_text(w / 2, h / 2, text=g, fill=MUTED, font=f)
        if add:
            cv.bind("<Button-1>", lambda e: self.on_add and self.on_add())
        else:
            cv.bind("<Button-1>", lambda e, v=g: self.pick(v))
            if g != "全部分组":
                cv.bind("<Double-Button-1>",
                        lambda e, v=g: self.on_rename and self.on_rename(v))
                cv.bind("<Button-3>", lambda e, v=g: self._chip_menu(e, v))
        cv.bind("<Enter>", lambda e, v=g: self._hover(v, True))
        cv.bind("<Leave>", lambda e, v=g: self._hover(v, False))
        return cv

    def _chip_menu(self, e, g):
        menu = tk.Menu(self, tearoff=0, bg=BG_CARD, fg=TEXT,
                       activebackground=SEL_BG, activeforeground=TEXT,
                       bd=0)
        menu.add_command(label=f"重命名分组「{g}」",
                         command=lambda: self.on_rename and self.on_rename(g))
        if self.on_merge:
            sub = tk.Menu(menu, tearoff=0, bg=BG_CARD, fg=TEXT,
                          activebackground=SEL_BG,
                          activeforeground=TEXT, bd=0)
            for other in self.groups:
                if other in ("全部分组", g):
                    continue
                sub.add_command(
                    label=f"合并到「{other}」",
                    command=lambda o=other: self.on_merge(g, o))
            menu.add_cascade(label=f"合并分组「{g}」到…", menu=sub)
        menu.add_command(label=f"删除分组「{g}」",
                         command=lambda: self.on_delete and self.on_delete(g))
        menu.tk_popup(e.x_root, e.y_root)

    def _chip_press(self, e, g):
        self.pick(g)
        if g != "全部分组" and self.on_reorder:
            b = self.buttons.get(g)
            self._chip_drag = {"g": g, "x": e.x_root, "y": e.y_root,
                               "active": False, "ghost": None,
                               "dx": e.x, "dy": e.y,
                               "w": b.winfo_width() if b else 80,
                               "order": [x for x in self.groups
                                         if x != "全部分组"]}

    def _chip_positions(self, order, skip=None, gap=None):
        """计算 chips 目标 x（全部分组固定首位）。"""
        xs, x = {}, 3
        seq = ["全部分组"] + [g for g in order if g != skip]
        for i, g in enumerate(seq):
            if gap is not None and i - 1 == gap and g != "全部分组":
                x += self._chip_drag["w"] + 6
            xs[g] = x
            b = self.buttons.get(g)
            x += (b.winfo_width() if b else 80) + 6
        return xs

    def _chip_slide(self, xs):
        for g, tx in xs.items():
            b = self.buttons.get(g)
            if b is None:
                continue
            sx = b.winfo_x()
            if sx == tx:
                b.place(x=tx, y=4)
                continue
            steps = 10

            def frame(i=0, b=b, sx=sx, tx=tx):
                if not b.winfo_exists():
                    return
                i += 1
                b.place(x=sx + (tx - sx) * ease_out(i / steps), y=4)
                if i < steps:
                    self.after(16, frame, i)
            frame()

    def _chip_motion(self, e):
        d = self._chip_drag
        if not d:
            return
        if not d["active"]:
            if abs(e.x_root - d["x"]) + abs(e.y_root - d["y"]) < 8:
                return
            d["active"] = True
            w, h = d["w"], 28

            def draw(cv, g=d["g"], w=w, h=h):
                draw_round_rect(cv, 1, 1, w - 1, h - 1, 14,
                                fill=BG_CHIP, outline=ACCENT, width=2,
                                dash=(5, 3))
                cv.create_text(w / 2, h / 2, text=g, fill=TEXT,
                               font=tkfont.Font(family=FONT, size=9))
            d["ghost"] = DragGhost(self, w, h, draw)
            b = self.buttons.get(d["g"])
            if b:
                b.place_forget()
            for g in self.buttons:
                if g != d["g"]:
                    bb = self.buttons[g]
                    bb.pack_forget()
                    bb.place(x=bb.winfo_x(), y=4)
            d["gap"] = d["order"].index(d["g"])
            self._chip_slide(self._chip_positions(
                d["order"], skip=d["g"], gap=d["gap"]))
        d["ghost"].move(e.x_root, e.y_root, d["dx"], d["dy"])
        # 落点：指针 x 对应槽位
        ix = e.x_root - self.inner.winfo_rootx()
        xs = self._chip_positions(d["order"], skip=d["g"])
        slots = sorted((xs[g], g) for g in d["order"] if g != d["g"])
        gap = sum(1 for x, _ in slots if ix > x)
        gap = max(0, min(len(d["order"]) - 1, gap))
        if gap != d.get("gap"):
            d["gap"] = gap
            self._chip_slide(self._chip_positions(
                d["order"], skip=d["g"], gap=gap))

    def _chip_release(self, e):
        d, self._chip_drag = self._chip_drag, None
        if not d or not d.get("active"):
            return
        if d.get("ghost"):
            d["ghost"].destroy()
        order = [x for x in d["order"] if x != d["g"]]
        order.insert(d.get("gap", len(order)), d["g"])
        self.set_groups(["全部分组"] + order)
        if self.on_reorder:
            self.on_reorder(order)

    def _hover(self, g, on):
        if g == self.value:
            return
        b = self.buttons.get(g)
        if b is not None:
            b.itemconfig(b._rect, fill=SEL_BG if on else BG_CHIP,
                         outline=BORDER_HOVER if on else BORDER)

    def pick(self, v):
        changed = v != self.value
        self.value = v
        self._paint()
        if changed:
            self.on_pick()

    def _paint(self):
        for g, b in self.buttons.items():
            on = g == self.value
            b.itemconfig(b._rect, fill=ACCENT if on else BG_CHIP,
                         outline=ACCENT if on else BORDER)
            b.itemconfig(b._label, fill="white" if on else MUTED)

    def get(self):
        return self.value



# ---------------- 书源列表面板（书源库/书源导入共用） ----------------
class SourcePanel(tk.Frame):
    def __init__(self, parent, app, kind):
        super().__init__(parent, bg=BG)
        self.app = app
        self.kind = kind            # lib / imp
        self.group_value = "全部分组"
        self.stat_filter = None     # ok/fail/unknown/dup/libdup
        self.col_filter = {}        # 标题右键列筛选 {列: 值}
        self.visible = []
        self.sort_key = None        # 标题点击排序（仅显示，不改手动顺序）
        self.sort_rev = False
        self._build()

    @property
    def sources(self):
        return self.app.lib_sources if self.kind == "lib" \
            else self.app.imp_sources

    @property
    def group_order(self):
        return self.app.lib_group_order if self.kind == "lib" \
            else self.app.imp_group_order

    def _build(self):
        app = self.app
        bar = app.panel(self)
        if self.kind == "lib":
            app.btn(bar, "＋ 新增书源", lambda: app.edit_source(self, None),
                    True).pack(side="left", padx=4)
            app.btn(bar, "编辑选中", self.edit_selected).pack(
                side="left", padx=4)
            app.btn(bar, "删除选中", self.delete_selected).pack(
                side="left", padx=4)
            app.btn(bar, "查重", self.show_dups).pack(side="left", padx=4)
            self.test_btn = app.btn(bar, "有效性检验", self.start_test,
                                    True)
            self.test_btn.pack(side="left", padx=4)
            app.btn(bar, "检验选中",
                    lambda: self.start_test(selected_only=True)).pack(
                        side="left", padx=4)
            app.btn(bar, "停止", app.stop_test).pack(side="left", padx=4)
            app.btn(bar, "导出JSON", self.export_json).pack(
                side="left", padx=4)
            app.btn(bar, "导出选中",
                    lambda: self.export_json(selected_only=True)).pack(
                        side="left", padx=4)
        else:
            app.btn(bar, "导入本地书源", self.import_local, True).pack(
                side="left", padx=4)
            self.url_entry = app.entry(bar, width=34)
            self.url_entry.pack(side="left", padx=(8, 4))
            self.url_entry.insert(0, "https://")
            app.btn(bar, "导入在线书源", self.import_online).pack(
                side="left", padx=4)
            app.btn(bar, "编辑选中", self.edit_selected).pack(
                side="left", padx=4)
            app.btn(bar, "删除选中", self.delete_selected).pack(
                side="left", padx=4)
            app.btn(bar, "清空", self.clear_all).pack(side="left", padx=4)
        bar2 = app.panel(self)
        if self.kind == "imp":
            app.btn(bar2, "查重", self.show_dups).pack(side="left", padx=4)
            app.btn(bar2, "与书源库查重", self.check_lib_dup,
                    True).pack(side="left", padx=4)
            self.test_btn = app.btn(bar2, "有效性检验", self.start_test)
            self.test_btn.pack(side="left", padx=4)
            app.btn(bar2, "检验选中",
                    lambda: self.start_test(selected_only=True)).pack(
                        side="left", padx=4)
            app.btn(bar2, "停止", app.stop_test).pack(side="left", padx=4)
            app.btn(bar2, "合并选中到书源库", self.merge_selected,
                    True).pack(side="left", padx=4)
            app.btn(bar2, "合并全部非重复", self.merge_all).pack(
                side="left", padx=4)
            app.label(bar2, "并发", muted=True).pack(side="left",
                                                     padx=(12, 2))
            ttk.Spinbox(bar2, from_=1, to=64, width=5,
                        textvariable=app.workers_var,
                        style="Dark.TSpinbox").pack(side="left")
            app.label(bar2, "超时秒", muted=True).pack(side="left",
                                                       padx=(8, 2))
            ttk.Spinbox(bar2, from_=3, to=60, width=5,
                        textvariable=app.timeout_var,
                        style="Dark.TSpinbox").pack(side="left")
        else:
            app.label(bar2, "搜索", bold=True).pack(side="left")
            self.search_entry = app.entry(bar2, width=26)
            self.search_entry.pack(side="left", padx=6)
            self.search_entry.bind("<KeyRelease>",
                                   lambda e: self.refresh())
            app.label(bar2, "状态", bold=True).pack(side="left",
                                                    padx=(10, 4))
            self.status_combo = ttk.Combobox(
                bar2, width=10, state="readonly", style="Dark.TCombobox",
                values=["全部", "有效", "失效", "需JS判定", "未测试",
                        "重复"])
            self.status_combo.set("全部")
            self.status_combo.pack(side="left")
            self.status_combo.bind(
                "<<ComboboxSelected>>",
                lambda e: (self.col_filter.clear(), self.refresh()))
            app.btn(bar2, "删除失效项", self.delete_failed).pack(
                side="left", padx=10)
            app.btn(bar2, "规范分组", self.normalize_groups).pack(
                side="left", padx=4)
            app.btn(bar2, "规范书源名", self.normalize_names).pack(
                side="left", padx=4)
            app.btn(bar2, "导出检验报告", self.export_report).pack(
                side="left", padx=4)
            app.label(bar2, "并发", muted=True).pack(side="left",
                                                     padx=(6, 2))
            ttk.Spinbox(bar2, from_=1, to=64, width=5,
                        textvariable=app.workers_var,
                        style="Dark.TSpinbox").pack(side="left")
            app.label(bar2, "超时秒", muted=True).pack(side="left",
                                                       padx=(8, 2))
            ttk.Spinbox(bar2, from_=3, to=60, width=5,
                        textvariable=app.timeout_var,
                        style="Dark.TSpinbox").pack(side="left")
            app.label(bar2, "单击选中 · Ctrl多选 · Ctrl+A全选 · 双击编辑 · 点标题排序",
                      muted=True, size=9).pack(side="left", padx=8)
        if self.kind == "imp":
            filt = app.panel(self)
            row = tk.Frame(filt, bg=BG_PANEL)
            row.pack(fill="x")
            app.label(row, "搜索", bold=True).pack(side="left")
            self.search_entry = app.entry(row, width=26)
            self.search_entry.pack(side="left", padx=6)
            self.search_entry.bind("<KeyRelease>",
                                   lambda e: self.refresh())
            app.label(row, "状态", bold=True).pack(side="left",
                                                   padx=(10, 4))
            self.status_combo = ttk.Combobox(
                row, width=10, state="readonly", style="Dark.TCombobox",
                values=["全部", "有效", "失效", "需JS判定", "未测试",
                        "重复", "与库重复"])
            self.status_combo.set("全部")
            self.status_combo.pack(side="left")
            self.status_combo.bind(
                "<<ComboboxSelected>>",
                lambda e: (self.col_filter.clear(), self.refresh()))
            app.btn(row, "删除失效项", self.delete_failed).pack(
                side="left", padx=10)
            app.btn(row, "规范分组", self.normalize_groups).pack(
                side="left", padx=4)
            app.btn(row, "规范书源名", self.normalize_names).pack(
                side="left", padx=4)
            app.label(row, "单击选中 · Ctrl多选 · Ctrl+A全选 · 双击编辑 · 点标题排序",
                      muted=True, size=9).pack(side="left", padx=8)
            self.chips_parent = filt
        else:
            self.chips_parent = bar2.master.master \
                if False else self._chips_host(bar2)
        self.chips = ChipRow(
            self.chips_parent, self._chip_pick,
            on_add=self.group_add, on_rename=self.group_rename,
            on_delete=self.group_delete, on_reorder=self.group_reorder,
            on_merge=self.group_merge)
        self.chips.pack(fill="x", pady=(6, 0))
        cols = [("name", "书源名称"), ("group", "分组"),
                ("type", "类型"), ("enabled", "启用"),
                ("explore", "发现"), ("search", "搜索"),
                ("dup", "是否重复"), ("status", "状态"),
                ("resp", "响应(ms)"),
                ("info", "检验说明"), ("url", "书源URL")]
        self.tree_wrap, self.tree = app.tree(
            self, cols,
            {"name": 200, "group": 140, "type": 70, "enabled": 55,
             "explore": 55, "search": 55, "dup": 70, "status": 90,
             "resp": 90, "info": 260, "url": 360},
            settings_key=self.kind)
        for st, fg in (("ok", OK_FG), ("fail", FAIL_FG),
                       ("testing", TESTING_FG), ("pending", MUTED),
                       ("unknown", WARN_FG), ("dup", WARN_FG),
                       ("libdup", WARN_FG)):
            self.tree.tag_configure(st, foreground=fg)
        self.tree_wrap.pack(fill="both", expand=True, padx=12, pady=6)
        self.tree.bind("<Double-1>", self._tree_double)
        self.tree.bind("<Button-1>", self._tree_click)
        self.tree.bind("<ButtonPress-3>", self._tree_menu)
        self.tree.bind("<Control-a>", self._select_all)
        self.tree.bind("<Control-A>", self._select_all)
        for key, title in cols:
            self.tree.heading(key, text=title,
                              command=lambda k=key: self.sort_by(k))
        p = app.panel(self)
        row = tk.Frame(p, bg=BG_PANEL)
        row.pack(fill="x")
        self.progress = ttk.Progressbar(
            row, mode="determinate",
            style="Dark.Horizontal.TProgressbar")
        self.progress.pack(side="left", fill="x", expand=True,
                           pady=(2, 2))
        self.progress_lbl = app.label(row, "0/0", muted=True, size=9)
        self.progress_lbl.pack(side="left", padx=(8, 2))

    def _chips_host(self, bar2):
        # 书源库页签：chips 放在筛选面板下方单独一行
        host = self.app.panel(self)
        return host

    # ---------- 状态/徽标 ----------
    def is_dup(self, idx):
        if idx in self.app.dups_of(self.kind):
            return True
        return self.is_lib_dup(idx)

    def is_lib_dup(self, idx):
        return self.kind == "imp" and idx in self.app.lib_dups

    def status_of(self, idx):
        # 状态只表示检验结果，重复单独看「是否重复」列
        return self.app.status_of_src(self.sources[idx]).get(
            "status", "pending")

    def badge_of(self, idx):
        st = self.status_of(idx)
        fg = {"ok": OK_FG, "fail": FAIL_FG, "testing": TESTING_FG,
              "unknown": WARN_FG, "dup": WARN_FG, "libdup": WARN_FG}.get(
                  st, MUTED)
        return STATUS_TEXT.get(st, st), fg

    # ---------- 刷新 ----------
    def ordered_groups(self):
        present = set()
        for s in self.sources:
            present.update(groups_of(s))
        order = [g for g in dict.fromkeys(self.group_order)
                 if g in present]
        rest = sorted(g for g in present if g not in order)
        return order + rest

    def refresh(self):
        groups = ["全部分组"] + self.ordered_groups()
        for g in self.group_order:
            if g not in groups:
                groups.append(g)
        self.chips.set_groups(groups)
        self.group_value = self.chips.get()
        kw = self.search_entry.get().strip().lower()
        status_sel = self.status_combo.get()
        self.visible = []
        for i, s in enumerate(self.sources):
            if self.group_value != "全部分组" and \
                    self.group_value not in groups_of(s):
                continue
            if kw:
                # 空格分多个关键词，每个都要命中 名称/网址/分组/注释 之一
                hay = " ".join(str(s.get(f) or "") for f in (
                    "bookSourceName", "bookSourceUrl",
                    "bookSourceGroup", "bookSourceComment")).lower()
                if not all(t in hay for t in kw.split()):
                    continue
            st = self.status_of(i)
            if self.stat_filter in FLAG_FIELDS:
                if not flag_on(s, FLAG_FIELDS[self.stat_filter]):
                    continue
            elif self.stat_filter and \
                    self.stat_filter.startswith("type"):
                if _source_type(s) != int(self.stat_filter[4:]):
                    continue
            elif self.stat_filter == "libdup":
                if not self.is_lib_dup(i):
                    continue
            elif self.stat_filter == "dup":
                if not self.is_dup(i):
                    continue
            elif self.stat_filter and st != self.stat_filter:
                continue
            if status_sel == "重复":
                if not self.is_dup(i):
                    continue
            elif status_sel == "与库重复":
                if not self.is_lib_dup(i):
                    continue
            elif status_sel != "全部" and \
                    STATUS_TEXT.get(st) != status_sel:
                continue
            if self.col_filter:
                vals = {
                    "enabled": "是" if flag_on(s, "enabled") else "否",
                    "explore": "是" if flag_on(
                        s, "enabledExplore") else "否",
                    "search": "是" if flag_on(
                        s, "enabledSearch") else "否",
                    "dup": "是" if self.is_dup(i) else "否",
                    "type": TYPE_TEXT.get(_source_type(s), "?"),
                    "group": None,
                    "status": STATUS_TEXT.get(
                        self.status_of(i), "未测试"),
                }
                if any((v not in groups_of(s)) if c == "group"
                       else vals.get(c) != v
                       for c, v in self.col_filter.items()):
                    continue
            self.visible.append(i)
        if getattr(self, "sort_key", None):
            self.visible.sort(key=lambda i: self._sort_val(i),
                              reverse=self.sort_rev)
        for item in self.tree.get_children():
            self.tree.delete(item)
        for i in self.visible:
            s = self.sources[i]
            st = self.app.status_of_src(s)
            self.tree.insert("", "end", iid=str(i), text="",
                             values=(
                                 _as_str(s.get("bookSourceName")),
                                 _as_str(s.get("bookSourceGroup"))
                                 or "未分组",
                                 TYPE_TEXT.get(_source_type(s), "?"),
                                 "是" if flag_on(s, "enabled") else "否",
                                 "是" if flag_on(s, "enabledExplore")
                                 else "否",
                                 "是" if flag_on(s, "enabledSearch")
                                 else "否",
                                 "是" if self.is_dup(i) else "否",
                                 STATUS_TEXT.get(self.status_of(i), ""),
                                 st.get("ms", ""), st.get("info", ""),
                                 _as_str(s.get("bookSourceUrl"))),
                             tags=(self.status_of(i),))
        self.app.update_stats()

    def _chip_pick(self):
        self.group_value = self.chips.get()
        self.refresh()

    # ---------- 选择 ----------
    def selected_idxs(self):
        sel = set()
        for iid in self.tree.selection():
            try:
                sel.add(int(iid))
            except ValueError:
                pass
        return sorted(i for i in sel if i < len(self.sources))

    def edit_selected(self):
        sel = self.selected_idxs()
        if sel:
            self.app.edit_source(self, sel[0])
        else:
            self.app.set_status("先选中一个书源")

    def delete_selected(self):
        sel = self.selected_idxs()
        if not sel:
            self.app.set_status("先选中要删除的书源")
            return
        if not messagebox.askyesno(
                "删除书源", f"确定删除选中的 {len(sel)} 个书源？"):
            return
        for i in sorted(sel, reverse=True):
            del self.sources[i]
        self.after_change(f"已删除 {len(sel)} 个书源")

    def delete_failed(self):
        idxs = [i for i in range(len(self.sources))
                if self.status_of(i) == "fail"]
        if not idxs:
            self.app.set_status("没有失效项")
            return
        if not messagebox.askyesno(
                "删除失效项", f"确定删除 {len(idxs)} 个失效书源？"):
            return
        for i in sorted(idxs, reverse=True):
            del self.sources[i]
        self.after_change(f"已删除 {len(idxs)} 个失效书源")

    def export_report(self):
        path = filedialog.asksaveasfilename(
            title="导出检验报告", defaultextension=".csv",
            initialfile="检验报告.csv",
            filetypes=[("CSV文件", "*.csv")])
        if not path:
            return
        import csv
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f)
            w.writerow(["书源名称", "分组", "是否重复", "状态",
                        "检验说明", "响应ms", "书源URL"])
            for i, s in enumerate(self.sources):
                st = self.app.status_of_src(s)
                w.writerow([s.get("bookSourceName") or "",
                            s.get("bookSourceGroup") or "",
                            "是" if self.is_dup(i) else "否",
                            STATUS_TEXT.get(self.status_of(i), ""),
                            st.get("info", ""), st.get("ms", ""),
                            s.get("bookSourceUrl") or ""])
        self.app.set_status(f"检验报告已导出到 {path}")

    def clear_all(self):
        if self.sources and messagebox.askyesno(
                "清空", f"清空导入列表的 {len(self.sources)} 个书源？"):
            self.sources.clear()
            self.app.lib_dups = set()
            self.after_change("导入列表已清空")

    def after_change(self, msg=""):
        if self.kind == "lib":
            self.app.save_library()
        self.app.recompute_dups()
        self.refresh()
        if msg:
            self.app.set_status(msg)

    # ---------- 排序 ----------
    def reorder_visible(self, new_order):
        positions = list(self.visible)
        items = [self.sources[i] for i in new_order]
        for pos, item in zip(positions, items):
            self.sources[pos] = item
        if self.kind == "lib":
            self.app.save_library()
        self.app.set_status("排序已更新")

    def _tree_double(self, e):
        iid = self.tree.identify_row(e.y)
        if iid:
            self.tree.selection_set(iid)
            self.app.edit_source(self, int(iid))

    def _tree_click(self, e):
        # 点击书源URL列在浏览器打开
        if e.state & 0x0005:  # Ctrl/Shift多选时不开
            return
        if self.tree.identify_column(e.x) == "#11":
            iid = self.tree.identify_row(e.y)
            if iid:
                url = self.tree.item(iid, "values")[10]
                if url:
                    import webbrowser
                    webbrowser.open(url.split("#")[0])

    def normalize_groups(self):
        base_of = {0: "小说源", 1: "小说源", 3: "小说源",
                   2: "图片源", 4: "视频源"}
        for i in self.visible:
            src = self.sources[i]
            special = "特殊" in _as_str(src.get("bookSourceGroup"))
            base = base_of.get(_source_type(src), "小说源")
            src["bookSourceGroup"] = base + \
                (",🔞特殊源" if special else "")
        order = ["小说源", "图片源", "视频源", "🔞特殊源"]
        if len(self.visible) < len(self.sources):
            # 只规范当前列表时不重置全部分组顺序，缺的规范组补到后面
            cur = list(self.group_order)
            order = cur + [g for g in order if g not in cur]
        if self.kind == "lib":
            self.app.lib_group_order = order
        else:
            self.app.imp_group_order = order
        self.after_change(
            f"当前列表 {len(self.visible)} 个书源分组已规范")

    def normalize_names(self):
        migrated = False
        for i in self.visible:
            src = self.sources[i]
            special = "特殊" in _as_str(src.get("bookSourceGroup"))
            name = re.sub(
                r"[\U0001F000-\U0001FAFF☀-➿⬀-⯿️\s]+", "",
                _as_str(src.get("bookSourceName")))
            old_key = src_key(src)
            src["bookSourceName"] = ("🔞" + name) if special else name
            new_key = src_key(src)
            if old_key != new_key and old_key in self.app.status:
                self.app.status[new_key] = \
                    self.app.status.pop(old_key)
                migrated = True
        if migrated:
            try:
                save_json_file(STATUS_PATH, self.app.status)
            except Exception:
                pass
        self.after_change(
            f"当前列表 {len(self.visible)} 个书源名称已规范")

    def _mark_special(self):
        sel = self.selected_idxs()
        base_of = {0: "小说源", 1: "小说源", 3: "小说源",
                   2: "图片源", 4: "视频源"}
        for i in sel:
            src = self.sources[i]
            groups = [g for g in groups_of(src) if g != "未分组"]
            if not any(g in ("小说源", "图片源", "视频源")
                       for g in groups):
                groups.insert(0, base_of.get(
                    _source_type(src), "小说源"))
            if "🔞特殊源" not in groups:
                groups.append("🔞特殊源")
            src["bookSourceGroup"] = ",".join(groups)
            name = _as_str(src.get("bookSourceName"))
            if not name.startswith("🔞"):
                old_key = src_key(src)
                src["bookSourceName"] = "🔞" + name
                new_key = src_key(src)
                if old_key in self.app.status:
                    self.app.status[new_key] = \
                        self.app.status.pop(old_key)
                    try:
                        save_json_file(STATUS_PATH, self.app.status)
                    except Exception:
                        pass
        self.after_change(f"{len(sel)} 个书源已标记为特殊源")

    def _move_to_group(self, group):
        sel = self.selected_idxs()
        for i in sel:
            self.sources[i]["bookSourceGroup"] = group
        self.after_change(
            f"{len(sel)} 个书源已移动到分组「{group}」")

    def _heading_menu(self, e):
        col_id = self.tree.identify_column(e.x)
        cols = list(self.tree["columns"])
        try:
            col = cols[int(col_id[1:]) - 1]
        except Exception:
            return
        if col == "group":
            options = self.ordered_groups()
        else:
            options = {
            "enabled": ["是", "否"], "explore": ["是", "否"],
            "search": ["是", "否"], "dup": ["是", "否"],
            "type": ["文本", "图片", "视频", "音频", "文件"],
            "status": ["有效", "失效", "需JS判定", "未测试"],
            }.get(col)
        if not options:
            return
        menu = tk.Menu(self.tree, tearoff=0, bg=BG_PANEL, fg=TEXT,
                       activebackground=SEL_BG, activeforeground=TEXT)
        cur = self.col_filter.get(col)
        for v in options:
            mark = "✓ " if cur == v else ""
            menu.add_command(
                label=f"{mark}{v}",
                command=lambda v=v: self._set_col_filter(col, v))
        menu.add_separator()
        menu.add_command(label="清除本列筛选",
                         command=lambda: self._set_col_filter(col, None))
        if self.col_filter:
            menu.add_command(label="清除全部列筛选",
                             command=lambda: self._set_col_filter(
                                 None, None))
        menu.tk_popup(e.x_root, e.y_root)

    def _set_col_filter(self, col, value):
        if col is None:
            self.col_filter = {}
        elif value is None:
            self.col_filter.pop(col, None)
        else:
            self.col_filter[col] = value
        self.refresh()

    def _tree_menu(self, e):
        if self.tree.identify_region(e.x, e.y) == "heading":
            self._heading_menu(e)
            return
        iid = self.tree.identify_row(e.y)
        if not iid:
            return
        sel = self.tree.selection()
        if iid not in sel:
            self.tree.selection_set(iid)
            sel = (iid,)
        idx = int(iid)  # iid即源下标
        src = self.sources[idx]
        menu = tk.Menu(self.tree, tearoff=0, bg=BG_PANEL, fg=TEXT,
                       activebackground=SEL_BG, activeforeground=TEXT)
        move_menu = tk.Menu(menu, tearoff=0, bg=BG_PANEL, fg=TEXT,
                            activebackground=SEL_BG,
                            activeforeground=TEXT)
        for g in self.ordered_groups():
            move_menu.add_command(
                label=g, command=lambda g=g: self._move_to_group(g))
        if len(sel) > 1:
            menu.add_command(
                label=f"检验选中（{len(sel)}个）",
                command=lambda: self.start_test(True))
            menu.add_cascade(
                label=f"移动到分组（{len(sel)}个）", menu=move_menu)
            menu.add_command(label="标记为特殊源",
                             command=self._mark_special)
            menu.add_command(
                label=f"删除选中（{len(sel)}个）",
                command=self.delete_selected)
        else:
            menu.add_command(
                label="在浏览器打开书源网址",
                command=lambda: __import__("webbrowser").open(
                    (src.get("bookSourceUrl") or "").split("#")[0]))
            menu.add_command(label="编辑书源",
                             command=lambda: self.edit_selected())
            menu.add_command(label="调试源",
                             command=lambda: self.app.debug_dialog(src))
            menu.add_command(label="检验源",
                             command=lambda: self.start_test(True))
            menu.add_cascade(label="移动到分组", menu=move_menu)
            menu.add_command(label="标记为特殊源",
                             command=self._mark_special)
            menu.add_separator()
            menu.add_command(label="删除源",
                             command=self.delete_selected)
        menu.tk_popup(e.x_root, e.y_root)

    def _select_all(self, e=None):
        self.tree.selection_set(self.tree.get_children())
        self.tree.focus_set()
        return "break"

    def _bind_tree_drag(self):
        state = {}

        def press(e):
            iid = self.tree.identify_row(e.y)
            state["iid"] = iid

        def motion(e):
            if self.sort_key:
                return
            iid = self.tree.identify_row(e.y)
            if not iid or not state.get("iid") or iid == state["iid"]:
                return
            order = [int(x) for x in self.tree.get_children()]
            src = int(state["iid"])
            dst = order.index(int(iid))
            order.remove(src)
            order.insert(dst, src)
            self.reorder_visible(order)
            self.refresh()
            self.tree.selection_set(str(src))
            state["iid"] = str(src)

        def release(e):
            iid = state.get("iid")
            if iid:
                self.drop_on_group(int(iid), e.x_root, e.y_root)
            state["iid"] = None

        self.tree.bind("<Button-1>", press, add="+")
        self.tree.bind("<B1-Motion>", motion, add="+")
        self.tree.bind("<ButtonRelease-1>", release, add="+")

    def drop_on_group(self, idx, x_root, y_root):
        for g, b in self.chips.buttons.items():
            if g in ("全部分组", "__add__"):
                continue
            bx, by = b.winfo_rootx(), b.winfo_rooty()
            if bx <= x_root <= bx + b.winfo_width() and \
                    by <= y_root <= by + b.winfo_height():
                self.sources[idx]["bookSourceGroup"] = g
                self.after_change(
                    f"「{self.sources[idx].get('bookSourceName')}」"
                    f"已移到分组 {g}")
                return True
        return False

    # ---------- 分组管理 ----------
    def _valid_group_name(self, name):
        if name in ("全部分组", "未分组") or \
                any(c in name for c in ",;，；"):
            messagebox.showerror(
                "分组名不合法",
                "不能用「全部分组/未分组」，也不能含逗号分号")
            return False
        return True

    def group_add(self):
        name = self.app.ask_text("新增分组", "分组名称")
        if not name or not self._valid_group_name(name):
            return
        if name not in self.group_order:
            self.group_order.append(name)
        # 新分组暂无书源时用一个占位记忆：直接切到该分组提示
        self.app.set_status(f"分组「{name}」已创建，拖拽列表行到分组"
                            "标签或编辑书源分组即可归入")
        if self.kind == "lib":
            self.app.save_library()
        self.refresh()

    def group_rename(self, old):
        new = self.app.ask_text("重命名分组", f"「{old}」改为", old)
        if not new or new == old or not self._valid_group_name(new):
            return
        for s in self.sources:
            parts = [new if p == old else p for p in groups_of(s)]
            s["bookSourceGroup"] = ",".join(
                p for p in parts if p != "未分组")
        order = self.group_order
        for i, g in enumerate(order):
            if g == old:
                order[i] = new
        self.after_change(f"分组已改名：{old} → {new}")

    def group_delete(self, group):
        n = sum(1 for s in self.sources if group in groups_of(s))
        if not messagebox.askyesno(
                "删除分组", f"删除分组「{group}」？其中 {n} 个书源"
                "将变为未分组（书源本身不删）。"):
            return
        for s in self.sources:
            parts = [p for p in groups_of(s) if p != group]
            s["bookSourceGroup"] = ",".join(
                p for p in parts if p != "未分组")
        if group in self.group_order:
            self.group_order.remove(group)
        self.after_change(f"分组「{group}」已删除")

    # ---------- 标题排序 ----------
    def _sort_val(self, i):
        s = self.sources[i]
        st = self.app.status_of_src(s)
        k = self.sort_key
        if k == "name":
            return _as_str(s.get("bookSourceName")).lower()
        if k == "group":
            return (_as_str(s.get("bookSourceGroup"))
                    or "未分组").lower()
        if k == "type":
            return _source_type(s)
        if k in FLAG_FIELDS:
            return flag_on(s, FLAG_FIELDS[k])
        if k == "dup":
            return self.is_dup(i)
        if k == "status":
            return STATUS_TEXT.get(self.status_of(i), "")
        if k == "resp":
            try:
                return float(st.get("ms"))
            except (TypeError, ValueError):
                return 10 ** 9
        if k == "info":
            return _as_str(st.get("info", ""))
        return _as_str(s.get("bookSourceUrl")).lower()

    def sort_by(self, key):
        if self.sort_key == key:
            self.sort_rev = not self.sort_rev
        else:
            self.sort_key, self.sort_rev = key, False
        titles = {"name": "书源名称", "group": "分组", "type": "类型",
                  "enabled": "启用", "explore": "发现", "search": "搜索",
                  "dup": "是否重复",
                  "status": "状态", "resp": "响应(ms)",
                  "info": "检验说明", "url": "书源URL"}
        for k, t in titles.items():
            mark = (" ▼" if self.sort_rev else " ▲") \
                if k == self.sort_key else ""
            self.tree.heading(k, text=t + mark)
        self.refresh()
        self.app.set_status("已按标题排序（仅显示顺序，手动排序未改；"
                            "排序状态下拖拽改序停用）")

    def group_merge(self, src_group, dst_group):
        """把 src_group 全部书源并入 dst_group，src_group 消失。"""
        n = 0
        for s in self.sources:
            parts = groups_of(s)
            if src_group in parts:
                n += 1
                parts = [dst_group if p == src_group else p
                         for p in parts]
                seen = []
                for p in parts:
                    if p not in seen and p != "未分组":
                        seen.append(p)
                s["bookSourceGroup"] = ",".join(seen)
        if src_group in self.group_order:
            self.group_order.remove(src_group)
        if dst_group not in self.group_order:
            self.group_order.append(dst_group)
        self.after_change(f"分组「{src_group}」的 {n} 个书源已合并到"
                          f"「{dst_group}」")

    def group_reorder(self, order):
        target = self.app.lib_group_order if self.kind == "lib" \
            else self.app.imp_group_order
        target[:] = list(order)
        if self.kind == "lib":
            self.app.save_library()
        self.refresh()

    # ---------- 查重 ----------
    def show_dups(self):
        dups = dup_map(self.sources)
        if not dups:
            messagebox.showinfo("查重", "没有重复书源"
                                "（按书源URL判定）。")
            self.stat_filter = None
            self.refresh()
            return
        groups = {}
        for i, k in dups.items():
            groups.setdefault(k, []).append(i)
        lines = []
        for k, idxs in groups.items():
            names = "、".join(self.sources[i].get("bookSourceName") or "?"
                              for i in idxs)
            lines.append(f"{k}\n  {names}")
        self.stat_filter = "dup"
        self.refresh()
        if messagebox.askyesno(
                "发现重复书源",
                f"共 {len(groups)} 组重复、{len(dups)} 个书源"
                "（列表已筛选显示）：\n\n" + "\n".join(lines[:15]) +
                "\n\n删除重复项、每组只保留第一个？"):
            keep = {min(idxs) for idxs in groups.values()}
            for i in sorted(dups, reverse=True):
                if i not in keep:
                    del self.sources[i]
            self.stat_filter = None
            self.after_change("重复项已删除，每组保留第一个")

    def check_lib_dup(self):
        self.app.recompute_dups()
        n = len(self.app.lib_dups)
        self.stat_filter = "libdup" if n else None
        self.refresh()
        if n:
            self.app.set_status(f"与书源库重复 {n} 个（已筛选显示）")
        else:
            messagebox.showinfo("与书源库查重",
                                "导入列表与书源库没有重复。")

    # ---------- 有效性检验 ----------
    def start_test(self, selected_only=False):
        idxs = self.selected_idxs() if selected_only else list(self.visible)
        if not idxs:
            self.app.set_status("没有可检验的书源")
            return
        self.app.start_test(self, idxs)

    # ---------- 导入/导出/合并 ----------
    def import_local(self):
        path = filedialog.askopenfilename(
            title="导入本地书源JSON",
            filetypes=[("JSON文件", "*.json"), ("所有文件", "*.*")])
        if not path:
            return
        try:
            with open(path, "rb") as f:
                raw = f.read()
            try:
                text = raw.decode("utf-8-sig")
            except UnicodeDecodeError:
                text = raw.decode("gb18030", "replace")
            items = parse_sources_text(text)
        except Exception as e:
            messagebox.showerror("导入失败", str(e))
            return
        if not items:
            messagebox.showerror(
                "导入失败", "未解析到书源（文件不是书源JSON，"
                "或书源缺少 bookSourceUrl）")
            return
        self.sources.extend(items)
        self.after_change(f"已导入 {len(items)} 个书源"
                          f"（列表共 {len(self.sources)} 个）")

    def import_online(self):
        url = self.url_entry.get().strip()
        if "src=" in url:      # legado://import/...?src= 拆包
            url = unquote(url.split("src=", 1)[1].split("&")[0])
        if not url.startswith("http"):
            self.app.set_status("请输入在线书源地址")
            return
        self.app.set_status(f"正在下载 {url} …")

        def work():
            try:
                status, text, _ = fetch(url, timeout=30)
                if status != 200:
                    raise RuntimeError(
                        f"下载失败：HTTP {status}，未导入")
                items = parse_sources_text(text)
                self.app.result_q.put(("import", self, items, None))
            except Exception as e:
                self.app.result_q.put(("import", self, None, str(e)))
        threading.Thread(target=work, daemon=True).start()

    def export_json(self, selected_only=False):
        idxs = self.selected_idxs() if selected_only else \
            list(range(len(self.sources)))
        if not idxs:
            self.app.set_status("没有可导出的书源")
            return
        path = filedialog.asksaveasfilename(
            title="导出书源JSON", defaultextension=".json",
            initialfile="bookSource.json",
            filetypes=[("JSON文件", "*.json")])
        if not path:
            return
        data = []
        for n, i in enumerate(idxs):
            s = copy.deepcopy(self.sources[i])
            s["customOrder"] = n
            data.append(s)
        save_json_file(path, data)
        self.app.set_status(f"已导出 {len(data)} 个书源到 {path}")

    def merge_selected(self):
        sel = self.selected_idxs()
        if not sel:
            self.app.set_status("先选中要合并的书源")
            return
        self._merge(sel)

    def merge_all(self):
        self.app.recompute_dups()
        idxs = [i for i in range(len(self.sources))
                if i not in self.app.lib_dups]
        if not idxs:
            self.app.set_status("没有非重复书源可合并")
            return
        self._merge(idxs, skip_dup=True)

    def _merge(self, idxs, skip_dup=False):
        lib_by_url = {norm_url(s.get("bookSourceUrl")): i
                      for i, s in enumerate(self.app.lib_sources)
                      if norm_url(s.get("bookSourceUrl"))}
        dup_sel = [i for i in idxs
                   if norm_url(self.sources[i].get("bookSourceUrl"))
                   and norm_url(self.sources[i].get("bookSourceUrl"))
                   in lib_by_url]
        overwrite = False
        if dup_sel and not skip_dup:
            ans = messagebox.askyesnocancel(
                "与书源库重复",
                f"选中 {len(idxs)} 个中有 {len(dup_sel)} 个与书源库"
                "重复。\n\n是 = 覆盖更新库中同URL书源\n"
                "否 = 跳过重复，只合并新的\n取消 = 不合并")
            if ans is None:
                return
            overwrite = ans
        added = updated = skipped = 0
        for i in idxs:
            s = copy.deepcopy(self.sources[i])
            k = norm_url(s.get("bookSourceUrl"))
            if k and k in lib_by_url:
                if overwrite:
                    self.app.lib_sources[lib_by_url[k]] = s
                    updated += 1
                else:
                    skipped += 1
            else:
                if k:
                    lib_by_url[k] = len(self.app.lib_sources)
                self.app.lib_sources.append(s)
                added += 1
        self.app.save_library()
        self.app.recompute_dups()
        self.app.lib_panel.refresh()
        self.refresh()
        self.app.set_status(
            f"合并完成：新增 {added}，覆盖 {updated}，跳过 {skipped}；"
            f"书源库共 {len(self.app.lib_sources)} 个")


# ---------------- 编辑对话框字段配置 ----------------
# (页签, [(标签, 路径, 类型)]) 类型: entry/text/check/type/group

FIELD_HELP = {
    "bookSourceName": "书源显示名称，必填。同站多版本可用不同名称区分。",
    "bookSourceUrl": "书源唯一标识，通常是站点首页地址，必填。同站多源可在后面加 #标记 区分（如 https://a.com#1），#后不发给服务器。",
    "bookSourceGroup": "分组名，多个分组用逗号分隔，如：通常书源,快速书源。",
    "bookSourceType": "0文本 1音频 2图片 3文件 4视频。自制只做文本/图片/视频。",
    "bookSourceComment": "注释说明，不参与解析。",
    "header": "请求头，JSON格式，如 {\"User-Agent\": \"...\"}。可写 <js>...</js> 动态生成。",
    "loginUrl": "登录页面地址，需要登录的站点填写。",
    "loginUi": "自定义登录界面配置（JSON数组），定义账号密码输入框。",
    "loginCheckJs": "登录状态检测JS，返回true表示已登录。",
    "jsLib": "JS库：JSON对象 {\"库名\": \"js文件URL\"} 或直接写JS代码，规则里的JS可调用其中函数。",
    "variableComment": "变量说明，提示用户该源需要填写的变量。",
    "concurrentRate": "并发率，如 1000 表示每秒1次，0不限。防反爬时调小。",
    "enabled": "是否启用该书源。",
    "enabledExplore": "是否启用发现页。",
    "enabledCookieJar": "是否保存并复用Cookie（登录态）。",
    "customButton": "是否启用自定义按钮（需配合JS）。",
    "eventListener": "是否启用事件监听。",
    "searchUrl": "搜索地址，{{key}}是关键词、{{page}}是页码。POST写法：地址,{\"method\":\"POST\",\"body\":\"wd={{key}}\"}。GBK站加 \"charset\":\"gbk\"。",
    "exploreUrl": "发现地址：JSON数组 [{\"title\":\"分类名\",\"url\":\"地址\"}]，地址里可用{{page}}翻页；也可写@js:动态生成。",
    "exploreScreen": "发现页筛选配置（JSON），定义分类筛选选项。",
    "bookUrlPattern": "详情页URL正则，匹配时直接按详情页解析。",
    "coverDecodeJs": "封面图片解密JS，result是图片字节。",
    "homepageModules": "主页模块配置JSON（阅读MD3扩展）。",
    "ruleReview": "段评规则JSON（阅读MD3扩展）。",
}
# 各规则组通用字段说明（按字段名后缀匹配）
RULE_HELP = {
    "bookList": "书籍列表规则：定位每个书籍条目。Default写法 class.类名@tag.li；CSS写法 @css:.list li；JSON写法 $.data[*]。条目内其他字段相对条目取。",
    "name": "书名规则，相对列表条目/详情页。例 class.title@text、tag.a@text、$.name。##正则##替换 可净化。",
    "author": "作者规则。例 class.author@text##作者[:：]##（去掉作者前缀）。",
    "intro": "简介规则。例 class.intro@text。",
    "kind": "分类规则。例 class.kind@text。",
    "lastChapter": "最新章节规则。例 class.last@text。",
    "coverUrl": "封面图地址规则。例 tag.img@src，懒加载图用 @data-src/@data-original。",
    "bookUrl": "详情页地址规则。例 class.title@href；条目本身是链接时写 href。",
    "wordCount": "字数规则。例 class.wordcount@text。",
    "checkKeyWord": "校验关键字：有效性检验时用这个词搜索，留空用默认词。",
    "tocUrl": "目录页地址规则：详情页和目录页分离时填，例 text.章节目录@href；目录就在详情页时留空。",
    "init": "详情页初始化JS，解析前执行，可设置变量。",
    "downloadUrls": "下载地址规则（文件类书源）。",
    "canReName": "是否允许改名，返回true/false的规则。",
    "chapterList": "章节列表规则。例 class.list@tag.li；倒序目录前面加 - 反转，如 -class.list@tag.li。",
    "chapterName": "章节名规则，相对章节条目。例 tag.a@text。",
    "chapterUrl": "章节地址规则。例 tag.a@href。",
    "nextTocUrl": "下一页目录地址规则，目录分页时填。例 text.下一页@href。",
    "updateTime": "章节更新时间规则。",
    "isVip": "VIP章节判断规则，返回true表示VIP章。",
    "isVolume": "卷名判断规则，返回true表示该条是卷标题。",
    "isPay": "付费章节判断规则。",
    "preUpdateJs": "目录更新前执行的JS。",
    "formatJs": "章节名格式化JS，result是章节名。",
    "content": "正文规则。小说例 class.content@text；漫画取图片 class.reader@tag.img@data-src；视频用<js>提取m3u8直链。",
    "nextContentUrl": "正文下一页地址规则。例 text.下一页@href。",
    "replaceRegex": "正文净化替换：正则##替换内容，多条用###分隔，或写JS。",
    "imageStyle": "漫画图片样式：FULL全宽等。",
    "title": "正文章节标题规则。",
    "subContent": "副正文规则（阅读MD3扩展）。",
    "callBackJs": "正文加载后回调JS。",
    "payAction": "付费购买动作JS。",
    "webJs": "WebView里执行的JS（webView正文时）。",
    "sourceRegex": "资源嗅探正则，匹配音视频直链。",
    "imageDecode": "漫画图片解密规则/JS。",
}


def field_help(path):
    if path in FIELD_HELP:
        return FIELD_HELP[path]
    return RULE_HELP.get(path.rsplit(".", 1)[-1],
                         "阅读3.0书源字段，规则语法：Default(class./tag./id./text.)、@css:、$.JSONPath、@xpath:、@js:/<js>、##净化##。")

EDIT_FIELDS = [
    ("基础", [
        ("书源名称", "bookSourceName", "entry"),
        ("书源URL", "bookSourceUrl", "entry"),
        ("书源分组", "bookSourceGroup", "group"),
        ("书源类型", "bookSourceType", "type"),
        ("书源注释", "bookSourceComment", "text"),
        ("请求头 header", "header", "text"),
        ("登录地址 loginUrl", "loginUrl", "entry"),
        ("登录界面 loginUi", "loginUi", "text"),
        ("登录检测 loginCheckJs", "loginCheckJs", "text"),
        ("JS库 jsLib", "jsLib", "text"),
        ("变量注释", "variableComment", "entry"),
        ("并发率 concurrentRate", "concurrentRate", "entry"),
        ("启用", "enabled", "check"),
        ("启用发现", "enabledExplore", "check"),
        ("启用CookieJar", "enabledCookieJar", "check"),
        ("自定义按钮", "customButton", "check"),
        ("事件监听", "eventListener", "check"),
    ]),
    ("搜索", [
        ("搜索地址 searchUrl", "searchUrl", "text"),
        ("书籍列表 bookList", "ruleSearch.bookList", "entry"),
        ("书名 name", "ruleSearch.name", "entry"),
        ("作者 author", "ruleSearch.author", "entry"),
        ("简介 intro", "ruleSearch.intro", "entry"),
        ("分类 kind", "ruleSearch.kind", "entry"),
        ("最新章节 lastChapter", "ruleSearch.lastChapter", "entry"),
        ("封面 coverUrl", "ruleSearch.coverUrl", "entry"),
        ("详情地址 bookUrl", "ruleSearch.bookUrl", "entry"),
        ("字数 wordCount", "ruleSearch.wordCount", "entry"),
        ("校验关键字", "ruleSearch.checkKeyWord", "entry"),
    ]),
    ("发现", [
        ("发现地址 exploreUrl", "exploreUrl", "explore"),
        ("书籍列表 bookList", "ruleExplore.bookList", "entry"),
        ("书名 name", "ruleExplore.name", "entry"),
        ("作者 author", "ruleExplore.author", "entry"),
        ("简介 intro", "ruleExplore.intro", "entry"),
        ("分类 kind", "ruleExplore.kind", "entry"),
        ("最新章节 lastChapter", "ruleExplore.lastChapter", "entry"),
        ("封面 coverUrl", "ruleExplore.coverUrl", "entry"),
        ("详情地址 bookUrl", "ruleExplore.bookUrl", "entry"),
        ("字数 wordCount", "ruleExplore.wordCount", "entry"),
        ("发现筛选 exploreScreen", "exploreScreen", "text"),
    ]),
    ("详情", [
        ("书名 name", "ruleBookInfo.name", "entry"),
        ("作者 author", "ruleBookInfo.author", "entry"),
        ("简介 intro", "ruleBookInfo.intro", "entry"),
        ("分类 kind", "ruleBookInfo.kind", "entry"),
        ("最新章节 lastChapter", "ruleBookInfo.lastChapter", "entry"),
        ("封面 coverUrl", "ruleBookInfo.coverUrl", "entry"),
        ("目录地址 tocUrl", "ruleBookInfo.tocUrl", "entry"),
        ("字数 wordCount", "ruleBookInfo.wordCount", "entry"),
        ("初始化 init", "ruleBookInfo.init", "text"),
        ("下载地址 downloadUrls", "ruleBookInfo.downloadUrls", "entry"),
        ("可改名 canReName", "ruleBookInfo.canReName", "entry"),
    ]),
    ("目录", [
        ("章节列表 chapterList", "ruleToc.chapterList", "entry"),
        ("章节名 chapterName", "ruleToc.chapterName", "entry"),
        ("章节地址 chapterUrl", "ruleToc.chapterUrl", "entry"),
        ("下一页目录 nextTocUrl", "ruleToc.nextTocUrl", "entry"),
        ("更新时间 updateTime", "ruleToc.updateTime", "entry"),
        ("VIP isVip", "ruleToc.isVip", "entry"),
        ("卷名 isVolume", "ruleToc.isVolume", "entry"),
        ("付费 isPay", "ruleToc.isPay", "entry"),
        ("预更新 preUpdateJs", "ruleToc.preUpdateJs", "text"),
        ("格式化 formatJs", "ruleToc.formatJs", "text"),
    ]),
    ("正文", [
        ("正文 content", "ruleContent.content", "entry"),
        ("下一页 nextContentUrl", "ruleContent.nextContentUrl", "entry"),
        ("替换净化 replaceRegex", "ruleContent.replaceRegex", "text"),
        ("图片样式 imageStyle", "ruleContent.imageStyle", "entry"),
        ("标题 title", "ruleContent.title", "entry"),
        ("副正文 subContent", "ruleContent.subContent", "entry"),
        ("回调 callBackJs", "ruleContent.callBackJs", "text"),
        ("购买 payAction", "ruleContent.payAction", "text"),
        ("WebJs webJs", "ruleContent.webJs", "text"),
        ("资源嗅探 sourceRegex", "ruleContent.sourceRegex", "entry"),
        ("图片解密 imageDecode", "ruleContent.imageDecode", "entry"),
    ]),
    ("其他", [
        ("详情URL正则 bookUrlPattern", "bookUrlPattern", "entry"),
        ("封面解密 coverDecodeJs", "coverDecodeJs", "text"),
        ("主页模块 homepageModules(JSON)", "homepageModules", "text"),
        ("段评规则 ruleReview(JSON)", "ruleReview", "text"),
    ]),
]


def get_path(d, path):
    cur = d
    for p in path.split("."):
        if not isinstance(cur, dict):
            return None
        cur = cur.get(p)
    return cur


def set_path(d, path, value):
    parts = path.split(".")
    cur = d
    for p in parts[:-1]:
        if not isinstance(cur.get(p), dict):
            cur[p] = {}
        cur = cur[p]
    if value in ("", None):
        cur.pop(parts[-1], None)
    else:
        cur[parts[-1]] = value


class App:
    def __init__(self, root):
        self.root = root
        root.title(APP_NAME)
        root.geometry("1400x880")
        root.minsize(1120, 660)
        root.configure(bg=BG)
        apply_dark_titlebar(root)
        self.settings = load_settings()
        lib = load_json_file(LIB_PATH, {})
        if isinstance(lib, list):
            lib = {"sources": lib, "group_order": []}
        if not isinstance(lib, dict):
            lib = {}
        raw_sources = lib.get("sources", [])
        self.lib_sources = [s for s in raw_sources
                            if isinstance(s, dict)] \
            if isinstance(raw_sources, list) else []
        raw_order = lib.get("group_order", [])
        self.lib_group_order = [g for g in raw_order
                                if isinstance(g, str)] \
            if isinstance(raw_order, list) else []
        self.imp_sources = []
        self.imp_group_order = []
        self.status = load_json_file(STATUS_PATH, {})
        if not isinstance(self.status, dict):
            self.status = {}
        self.lib_dups = set()
        self._dups_cache = {}
        self.testing = False
        self.stop_event = threading.Event()
        self.result_q = queue.Queue()
        self.workers_var = tk.IntVar(value=16)
        self.timeout_var = tk.IntVar(value=15)
        self.generated = None
        self.current_tab = "lib"
        self._build_style()
        self._build_ui()
        self.recompute_dups()
        self.lib_panel.refresh()
        self.imp_panel.refresh()
        root.after(120, self._poll_results)
        if not self.lib_sources:
            self.set_status("书源库为空：到「书源导入」导入书源后合并，"
                            "或到「书源制作」按网址生成")
        else:
            self.set_status(f"书源库已载入 {len(self.lib_sources)} 个书源")

    # ---------- 样式/控件（同 IPTV管理） ----------
    def _build_style(self):
        s = ttk.Style()
        try:
            s.theme_use("clam")
        except Exception:
            pass
        s.configure("Dark.Treeview", background=BG_CARD,
                    fieldbackground=BG_CARD, foreground=TEXT,
                    rowheight=34, font=(FONT, 10), borderwidth=0,
                    relief="flat", bordercolor=BG_CARD,
                    lightcolor=BG_CARD, darkcolor=BG_CARD)
        s.map("Dark.Treeview", bordercolor=[("focus", BG_CARD)])
        s.configure("Dark.Treeview.Heading", background=BG_HEAD,
                    foreground=MUTED, font=(FONT, 10, "bold"),
                    relief="flat", borderwidth=0)
        s.map("Dark.Treeview", background=[("selected", SEL_BG)],
              foreground=[("selected", TEXT)])
        s.configure("Dark.Treeview.Heading", bordercolor=BG_HEAD,
                    lightcolor=BG_HEAD, darkcolor=BG_HEAD)
        s.map("Dark.Treeview.Heading",
              background=[("active", SEL_BG)],
              foreground=[("active", TEXT)],
              bordercolor=[("active", BORDER_HOVER)],
              lightcolor=[("active", SEL_BG)],
              darkcolor=[("active", SEL_BG)])
        s.configure("Dark.Horizontal.TProgressbar", background=ACCENT,
                    troughcolor=BG_PANEL, borderwidth=0, thickness=6,
                    bordercolor=BG_PANEL, lightcolor=ACCENT,
                    darkcolor=ACCENT)
        for style in ("Dark.TCombobox", "Dark.TSpinbox"):
            s.configure(style, fieldbackground=BG_INPUT,
                        background=BG_CHIP, foreground=TEXT,
                        font=(FONT, 10), arrowcolor=MUTED, relief="flat",
                        borderwidth=1, bordercolor=BORDER,
                        lightcolor=BG_INPUT, darkcolor=BG_INPUT,
                        selectbackground=BG_INPUT, selectforeground=TEXT,
                        insertcolor=TEXT)
            s.map(style, fieldbackground=[("readonly", BG_INPUT)],
                  foreground=[("readonly", TEXT)],
                  bordercolor=[("focus", ACCENT)])
        self.root.option_add("*TCombobox*Listbox.background", BG_CARD)
        self.root.option_add("*TCombobox*Listbox.foreground", TEXT)
        self.root.option_add("*TCombobox*Listbox.selectBackground", SEL_BG)
        self.root.option_add("*TCombobox*Listbox.selectForeground", TEXT)
        self.root.option_add("*TCombobox*Listbox.borderWidth", 0)

    def btn(self, parent, text, command, primary=False):
        return RoundedButton(parent, text, command, primary=primary)

    def entry(self, parent, width=30):
        return RoundedEntry(parent, width=width)

    def label(self, parent, text, bold=False, muted=False, size=10):
        return tk.Label(parent, text=text, bg=parent["bg"],
                        fg=MUTED if muted else TEXT,
                        font=(FONT, size, "bold" if bold else "normal"))

    def panel(self, parent):
        p = RoundedPanel(parent)
        p.pack(fill="x", padx=14, pady=5)
        return p.inner

    def rounded_box(self, parent, expand=False):
        p = RoundedPanel(parent, expand_inner=expand)
        if expand:
            p.pack(fill="both", expand=True, padx=14, pady=6)
        else:
            p.pack(fill="x", padx=14, pady=8)
        return p.inner

    def tree(self, parent, cols, widths, settings_key=None):
        wrap = RoundedPanel(parent, padx=8, pady=8, expand_inner=True)
        inner = wrap.inner
        tv = ttk.Treeview(inner, columns=[c[0] for c in cols],
                          show="headings", style="Dark.Treeview")
        saved = {}
        if settings_key:
            saved = (self.settings.get("tree_widths") or {}).get(
                settings_key) or {}

        def col_w(key, default):
            try:
                return max(30, int(saved.get(key, default)))
            except Exception:
                return default
        for key, title in cols:
            tv.heading(key, text=title)
            tv.column(key, width=col_w(key, widths[key]), stretch=False,
                      anchor="center" if key in
                      ("status", "type", "resp", "enabled",
                       "explore", "search", "dup") else "w")
        vsb = RoundedScrollbar(inner, orient="vertical",
                               command=tv.yview, bg=BG_PANEL)
        hsb = RoundedScrollbar(inner, orient="horizontal",
                               command=tv.xview, bg=BG_PANEL)
        tv.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        tv.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns", padx=(4, 0))
        hsb.grid(row=1, column=0, sticky="ew", pady=(4, 0))
        inner.rowconfigure(0, weight=1)
        inner.columnconfigure(0, weight=1)
        if settings_key:
            def _save_widths(e=None, tv=tv, cols=cols, key=settings_key):
                try:
                    if e is not None and tv.identify_region(
                            e.x, e.y) != "separator":
                        return
                except Exception:
                    pass
                tv.after_idle(lambda: self._persist_tree_widths(
                    key, tv, cols))
            tv.bind("<ButtonRelease-1>", _save_widths, add="+")
        return wrap, tv

    def _persist_tree_widths(self, key, tv, cols):
        try:
            widths = {}
            for k, _t in cols:
                widths[k] = tv.column(k, "width")
        except Exception:
            return
        self.settings.setdefault("tree_widths", {})[key] = widths
        save_settings(self.settings)

    def logo_image(self, logo, name="", w=132, h=66):
        return None     # 书源卡片图标区显示首字（同台标墙布局）

    def set_status(self, msg):
        self.status_lbl.configure(text=msg)

    # ---------- 主界面 ----------
    def _build_ui(self):
        header = tk.Frame(self.root, bg=BG_HEAD)
        header.pack(fill="x")
        tk.Frame(self.root, bg=BORDER, height=1).pack(fill="x")
        top = tk.Frame(header, bg=BG_HEAD)
        top.pack(fill="x", padx=16, pady=(10, 4))
        tk.Label(top, text=APP_NAME, bg=BG_HEAD, fg=TEXT,
                 font=(FONT, 16, "bold")).pack(side="left")
        tk.Label(top, text="书源库 · 书源制作 · 书源导入", bg=BG_HEAD,
                 fg=MUTED, font=(FONT, 9)).pack(side="left", padx=10,
                                                pady=(6, 0))
        cards = tk.Frame(header, bg=BG_HEAD)
        cards.pack(fill="x", padx=16, pady=(4, 12))
        self.stat_row = tk.Frame(cards, bg=BG_HEAD)
        self.stat_row.pack(side="left")
        self.stat_cards = {}

        tabbar = tk.Frame(self.root, bg=BG)
        tabbar.pack(fill="x", padx=14, pady=(10, 2))
        self.tab_btns = {}
        for key, title in (("lib", "书源库"), ("make", "书源制作"),
                           ("imp", "书源导入")):
            b = RoundedButton(tabbar, title,
                              lambda k=key: self._switch_tab(k),
                              font_size=11, padx=24, height=38, radius=11)
            b.pack(side="left", padx=(0, 8))
            self.tab_btns[key] = b
        statusbar = tk.Frame(self.root, bg=BG_HEAD)
        statusbar.pack(side="bottom", fill="x")
        tk.Frame(self.root, bg=BORDER, height=1).pack(side="bottom",
                                                      fill="x")
        self.status_lbl = tk.Label(statusbar, text="", bg=BG_HEAD,
                                   fg=MUTED, font=(FONT, 9))
        self.status_lbl.pack(side="left", padx=14, pady=6)
        tk.Label(statusbar,
                 text="有效性检验=真实搜索+规则取数；JS源标记需JS判定",
                 bg=BG_HEAD, fg=MUTED, font=(FONT, 9)).pack(
                     side="right", padx=14, pady=6)
        container = tk.Frame(self.root, bg=BG)
        container.pack(fill="both", expand=True)
        self.lib_panel = SourcePanel(container, self, "lib")
        self.imp_panel = SourcePanel(container, self, "imp")
        self.tab_make = tk.Frame(container, bg=BG)
        self._build_make_tab()
        self._switch_tab("lib")

    def _switch_tab(self, key):
        self.current_tab = key
        for w in (self.lib_panel, self.imp_panel, self.tab_make):
            w.pack_forget()
        {"lib": self.lib_panel, "imp": self.imp_panel,
         "make": self.tab_make}[key].pack(fill="both", expand=True)
        for k, b in self.tab_btns.items():
            b.set_primary(k == key)
        self._build_stat_cards()
        self.update_stats()

    def _build_stat_cards(self):
        for c in self.stat_cards.values():
            c.destroy()
        self.stat_cards = {}
        if self.current_tab == "make":
            specs = (("lib_total", "书源库总数", TEXT, None),)
        elif self.current_tab == "imp":
            specs = (("total", "导入总数", TEXT, "__all__"),
                     ("enabled", "启用", OK_FG, "enabled"),
                     ("explore", "发现", TESTING_FG, "explore"),
                     ("search", "搜索", TESTING_FG, "search"),
                     ("ok", "有效", OK_FG, "ok"),
                     ("fail", "失效", FAIL_FG, "fail"),
                     ("unknown", "需JS判定", WARN_FG, "unknown"),
                     ("dup", "重复", WARN_FG, "dup"),
                     ("libdup", "与库重复", WARN_FG, "libdup"),
                     ("type0", "文本", TEXT, "type0"),
                     ("type2", "图片", TEXT, "type2"),
                     ("type4", "视频", TEXT, "type4"),
                     ("type1", "音频", TEXT, "type1"),
                     ("type3", "文件", TEXT, "type3"))
        else:
            specs = (("total", "书源总数", TEXT, "__all__"),
                     ("enabled", "启用", OK_FG, "enabled"),
                     ("explore", "发现", TESTING_FG, "explore"),
                     ("search", "搜索", TESTING_FG, "search"),
                     ("ok", "有效", OK_FG, "ok"),
                     ("fail", "失效", FAIL_FG, "fail"),
                     ("unknown", "需JS判定", WARN_FG, "unknown"),
                     ("dup", "重复", WARN_FG, "dup"),
                     ("type0", "文本", TEXT, "type0"),
                     ("type2", "图片", TEXT, "type2"),
                     ("type4", "视频", TEXT, "type4"),
                     ("type1", "音频", TEXT, "type1"),
                     ("type3", "文件", TEXT, "type3"))
        for key, title, fg, filt in specs:
            cmd = (lambda f=filt: self._stat_click(f)) if filt else None
            card = StatCard(self.stat_row, title, fg, command=cmd)
            card.pack(side="left", padx=(0, 10))
            self.stat_cards[key] = card

    def _stat_click(self, filt):
        panel = self.lib_panel if self.current_tab == "lib" \
            else self.imp_panel
        panel.col_filter = {}
        if filt == "__all__":
            panel.stat_filter = None
            panel.status_combo.set("全部")
        else:
            panel.stat_filter = None if panel.stat_filter == filt \
                else filt
        panel.refresh()

    def status_of_src(self, src):
        st = self.status.get(src_key(src))
        if isinstance(st, dict):
            return st
        if st is not None:
            return {}   # status.json被改成非对象形状时不崩
        # 旧版本改名后key对不上：按URL回退匹配并迁移
        # （含旧版norm不保留#标记的key）
        url_norm = norm_url(src.get("bookSourceUrl"))
        prefixes = {url_norm + "|",
                    url_norm.split("#")[0] + "|"}
        cands = [k for k in self.status
                 if any(k.startswith(px) for px in prefixes)]
        if len(cands) == 1:
            self.status[src_key(src)] = self.status.pop(cands[0])
            st = self.status[src_key(src)]
            return st if isinstance(st, dict) else {}
        return {}

    def update_stats(self):
        if not hasattr(self, "stat_cards"):
            return
        if self.current_tab == "make":
            if "lib_total" in self.stat_cards:
                self.stat_cards["lib_total"].config(
                    text=str(len(self.lib_sources)))
            return
        panel = self.lib_panel if self.current_tab == "lib" \
            else self.imp_panel
        # 顶部统计跟随当前分组（全部分组=总数）
        group = getattr(panel, "group_value", "全部分组")
        idxs = [i for i in range(len(panel.sources))
                if group == "全部分组"
                or group in groups_of(panel.sources[i])]
        counts = {"total": len(idxs), "ok": 0, "fail": 0,
                  "unknown": 0, "dup": 0, "libdup": 0,
                  "enabled": 0, "explore": 0, "search": 0,
                  "type0": 0, "type1": 0, "type2": 0,
                  "type3": 0, "type4": 0}
        for i in idxs:
            st = panel.status_of(i)
            if st in counts:
                counts[st] += 1
            if panel.is_dup(i):
                counts["dup"] += 1
            if panel.is_lib_dup(i):
                counts["libdup"] += 1
            for key, field in FLAG_FIELDS.items():
                if flag_on(panel.sources[i], field):
                    counts[key] += 1
            t = _source_type(panel.sources[i])
            if f"type{t}" in counts:
                counts[f"type{t}"] += 1
        for key, card in self.stat_cards.items():
            n = counts.get(key, 0)
            card.config(text=str(n))
            card.set_active(panel.stat_filter is None
                            if key == "total"
                            else panel.stat_filter == key)
            card.pack_forget()
            if key == "total" or n > 0:
                card.pack(side="left", padx=(0, 10))

    # ---------- 数据 ----------
    def save_library(self):
        for n, s in enumerate(self.lib_sources):
            s["customOrder"] = n
        try:
            save_json_file(LIB_PATH,
                           {"group_order": self.lib_group_order,
                            "sources": self.lib_sources})
        except Exception as e:
            messagebox.showerror(
                "书源库保存失败",
                f"保存到 {LIB_PATH} 失败：{e}\n"
                "内存中的修改还在，请检查磁盘/权限后随便改动一处"
                "触发重新保存，或先导出JSON备份。")

    def recompute_dups(self):
        self._dups_cache = {"lib": dup_map(self.lib_sources),
                            "imp": dup_map(self.imp_sources)}
        lib_urls = {norm_url(s.get("bookSourceUrl"))
                    for s in self.lib_sources} - {""}
        self.lib_dups = {i for i, s in enumerate(self.imp_sources)
                         if norm_url(s.get("bookSourceUrl"))
                         and norm_url(s.get("bookSourceUrl"))
                         in lib_urls}

    def dups_of(self, kind):
        return self._dups_cache.get(kind, {})

    def ask_text(self, title, label, initial=""):
        dlg = tk.Toplevel(self.root)
        apply_dark_titlebar(dlg)
        dlg.title(title)
        dlg.geometry("420x190")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        dlg.grab_set()
        inner = self.rounded_box(dlg)
        self.label(inner, label, bold=True).pack(anchor="w", pady=(4, 6))
        ent = self.entry(inner, width=40)
        ent.insert(0, initial)
        ent.pack(fill="x")
        ent.focus_set()
        result = []
        bot = tk.Frame(dlg, bg=BG)
        bot.pack(fill="x", padx=14, pady=10)

        def ok():
            result.append(ent.get().strip())
            dlg.destroy()
        RoundedButton(bot, "确定", ok, primary=True).pack(side="right",
                                                          padx=4)
        RoundedButton(bot, "取消", dlg.destroy).pack(side="right",
                                                     padx=4)
        ent.bind("<Return>", lambda e: ok())
        self.root.wait_window(dlg)
        return result[0] if result else ""

    # ---------- 有效性检验 ----------
    def start_test(self, panel, idxs):
        if self.testing:
            self.set_status("检验进行中，先停止再重新开始")
            return
        self.testing = True
        self.stop_event.clear()
        panel.progress.configure(maximum=len(idxs), value=0)
        panel.progress_lbl.configure(text=f"0/{len(idxs)}")
        self._test_panel = panel
        self._test_total = len(idxs)
        self._test_done = 0
        for i in idxs:
            self.status[src_key(panel.sources[i])] = \
                {"status": "testing", "info": "", "ms": ""}
        # 主线程先快照：工作线程不再读panel.sources，
        # 检验中删/排列表不会让线程下标越界卡死
        snapshot = [(i, src_key(panel.sources[i]),
                     copy.deepcopy(panel.sources[i]))
                    for i in idxs]
        panel.refresh()
        workers = min(32, max(1, self.workers_var.get()))
        timeout = max(3, self.timeout_var.get())

        def work():
            host_sems = {}
            host_lock = threading.Lock()

            def run_one(src):
                host = urlparse(
                    _as_str(src.get("bookSourceUrl"))
                    .split("#")[0]).netloc
                with host_lock:
                    sem = host_sems.setdefault(
                        host, threading.Semaphore(2))
                with sem:
                    return test_source(src, timeout)
            with ThreadPoolExecutor(max_workers=workers) as ex:
                futs = {}
                for i, key, src in snapshot:
                    if self.stop_event.is_set():
                        break
                    futs[ex.submit(run_one, src)] = (i, key)
                for fut in as_completed(futs):
                    if self.stop_event.is_set():
                        break
                    i, key = futs[fut]
                    try:
                        st, info, ms = fut.result()
                    except Exception as e:
                        st, info, ms = "fail", str(e), 0
                    self.result_q.put(
                        ("test", panel, i, key, st, info, ms))
            self.result_q.put(("test_done", panel))
        threading.Thread(target=work, daemon=True).start()
        self.set_status(f"正在检验 {len(idxs)} 个书源…")

    def stop_test(self):
        self.stop_event.set()
        self.set_status("已请求停止检验")

    def _poll_results(self):
        try:
            while True:
                msg = self.result_q.get_nowait()
                kind = msg[0]
                if kind == "test":
                    _, panel, i, key, st, info, ms = msg
                    self.status[key] = \
                        {"status": st, "info": info, "ms": ms}
                    if i >= len(panel.sources) or \
                            src_key(panel.sources[i]) != key:
                        # 检验期间列表已变动：状态已按key存好，
                        # 行内刷新跳过（test_done会全量refresh）
                        i = -1
                    self._test_done += 1
                    panel.progress.configure(value=self._test_done)
                    panel.progress_lbl.configure(
                        text=f"{self._test_done}/{self._test_total}")
                    if i >= 0 and panel.tree.exists(str(i)):
                        # 按列名定位，避免加列后写错位
                        cols = list(panel.tree["columns"])
                        vals = list(panel.tree.item(str(i), "values"))
                        if len(vals) == len(cols):
                            vals[cols.index("status")] = \
                                STATUS_TEXT.get(st, st)
                            vals[cols.index("resp")] = ms
                            vals[cols.index("info")] = info
                            panel.tree.item(str(i), values=vals,
                                            tags=(st,))
                    self.update_stats()
                elif kind == "test_done":
                    self.testing = False
                    save_json_file(STATUS_PATH, self.status)
                    msg_panel = msg[1]
                    msg_panel.refresh()
                    self.set_status(
                        f"检验完成 {self._test_done}/{self._test_total}")
                elif kind == "import":
                    _, panel, items, err = msg
                    if err:
                        messagebox.showerror("在线导入失败", err)
                    elif not items:
                        messagebox.showerror(
                            "在线导入失败",
                            "未解析到书源（地址返回的不是书源JSON，"
                            "或书源缺少 bookSourceUrl）")
                    else:
                        panel.sources.extend(items)
                        panel.after_change(
                            f"已导入 {len(items)} 个书源"
                            f"（列表共 {len(panel.sources)} 个）")
                elif kind == "debug_log":
                    _, txt, line = msg
                    try:
                        txt.insert("end", line + "\n")
                        txt.see("end")
                    except Exception:
                        pass
                elif kind == "make_log":
                    self.make_log.insert("end", msg[1] + "\n")
                    self.make_log.see("end")
                elif kind == "make_done":
                    self._making = False
                    _, source, report, err = msg
                    self.make_btn.set_primary(True)
                    if err:
                        self.make_log.insert("end", f"生成失败：{err}\n")
                        self.set_status(f"生成失败：{err}")
                    else:
                        self.generated = source
                        self.make_json.delete("1.0", "end")
                        self.make_json.insert(
                            "1.0", json.dumps([source],
                                              ensure_ascii=False,
                                              indent=2))
                        self.make_log.insert(
                            "end", "生成完成，可保存到书源库或导出JSON\n")
                        self.set_status(
                            f"已生成书源「{source['bookSourceName']}」")
                    self.make_log.see("end")
        except queue.Empty:
            pass
        except Exception:
            pass
        finally:
            self.root.after(120, self._poll_results)

    # ---------- 书源制作页签 ----------
    def _build_make_tab(self):
        bar = self.panel(self.tab_make)
        self.label(bar, "网站网址", bold=True).pack(side="left")
        self.make_url = self.entry(bar, width=44)
        self.make_url.pack(side="left", padx=6)
        self.make_url.insert(0, "https://")
        self.label(bar, "搜索关键词", bold=True).pack(side="left",
                                                      padx=(10, 4))
        self.make_kw = self.entry(bar, width=14)
        self.make_kw.pack(side="left", padx=4)
        self.make_kw.insert(0, "我的")
        self.label(bar, "类型", bold=True).pack(side="left", padx=(10, 4))
        self.make_type = ttk.Combobox(
            bar, width=10, state="readonly", style="Dark.TCombobox",
            values=["自动识别", "文本", "图片", "视频"])
        self.make_type.pack(side="left", padx=4)
        self.make_type.set("自动识别")
        self.label(bar, "分组", bold=True).pack(side="left", padx=(10, 4))
        self.make_group = self.entry(bar, width=14)
        self.make_group.pack(side="left", padx=4)
        self.make_group.insert(0, "自制书源")
        self.make_btn = self.btn(bar, "开始生成", self.start_make, True)
        self.make_btn.pack(side="left", padx=8)
        self.btn(bar, "编辑书源", self.edit_generated).pack(
            side="left", padx=4)
        self.help_btn(
            bar, "书源制作",
            "输入文本/图片/视频站首页网址，自动分析搜索表单→搜索结果"
            "→详情→目录→正文→发现页，逐站推导规则并自验证。\n\n"
            "类型可选自动识别/文本/图片/视频。生成后可点「编辑书源」"
            "用和书源库一样的表单界面手动改规则（每个字段旁有？"
            "说明），也可直接改右侧JSON。\n\n"
            "搜索需验证码或接口无响应时，改用分类页推导规则，日志会"
            "说明。JS渲染/登录站生成不了，需手动补规则。").pack(
            side="left", padx=4)
        self.btn(bar, "保存到书源库", self.save_generated).pack(
            side="left", padx=4)
        self.btn(bar, "导出JSON", self.export_generated).pack(
            side="left", padx=4)
        hint = self.panel(self.tab_make)
        self.label(hint, "输入文本/图片/视频站首页网址，自动分析搜索表单→搜索结果"
                   "→详情→目录→正文，生成阅读3.0书源并自验证每一步。"
                   "适用于有搜索表单的传统HTML站点；JS渲染/验证码/"
                   "登录站需生成后到书源库手动补规则。",
                   muted=True, size=9).pack(anchor="w")
        body = tk.Frame(self.tab_make, bg=BG)
        body.pack(fill="both", expand=True, padx=14, pady=6)
        left = RoundedPanel(body, expand_inner=True)
        left.pack(side="left", fill="both", expand=True, padx=(0, 6))
        self.label(left.inner, "生成日志", bold=True).pack(anchor="w")
        self.make_log = tk.Text(left.inner, bg=BG_INPUT, fg=TEXT,
                                font=(FONT, 10), relief="flat",
                                insertbackground=TEXT, wrap="word",
                                height=20)
        self.make_log.pack(fill="both", expand=True, pady=6)
        right = RoundedPanel(body, expand_inner=True)
        right.pack(side="left", fill="both", expand=True, padx=(6, 0))
        self.label(right.inner, "生成的书源JSON（可直接修改后保存）",
                   bold=True).pack(anchor="w")
        self.make_json = tk.Text(right.inner, bg=BG_INPUT, fg=TEXT,
                                 font=("Consolas", 10), relief="flat",
                                 insertbackground=TEXT, wrap="none",
                                 height=20)
        self.make_json.pack(fill="both", expand=True, pady=6)

    def start_make(self):
        if getattr(self, "_making", False):
            self.set_status("正在制作中，等完成再点")
            return
        self._making = True
        url = self.make_url.get().strip()
        kw = self.make_kw.get().strip() or "我的"
        if not url or url == "https://":
            self._making = False
            self.set_status("先输入网站网址")
            return
        ftype = {"文本": 0, "图片": 2, "视频": 4}.get(
            self.make_type.get())
        group = self.make_group.get().strip()
        self.make_log.delete("1.0", "end")
        self.set_status(f"正在分析 {url} …")

        def log(s):
            self.result_q.put(("make_log", s))

        def work():
            try:
                source, report = generate_source(
                    url, kw, log=log, force_type=ftype)
                if group:
                    source["bookSourceGroup"] = group
                self.result_q.put(("make_done", source, report, None))
            except Exception as e:
                self.result_q.put(("make_done", None, None, str(e)))
        threading.Thread(target=work, daemon=True).start()

    def edit_generated(self):
        try:
            src = self._generated_from_text()
        except Exception as e:
            messagebox.showerror("JSON有误", str(e))
            return
        if src is None:
            self.set_status("先生成书源，或右侧JSON有误")
            return
        import types as _types
        holder = _types.SimpleNamespace(sources=[src])
        holder.ordered_groups = lambda: sorted({
            g for s_ in self.lib_sources for g in groups_of(s_)})
        def after_change(msg):
            self.generated = holder.sources[0]
            self.make_json.delete("1.0", "end")
            self.make_json.insert(
                "1.0", json.dumps([self.generated],
                                  ensure_ascii=False, indent=2))
            self.set_status(msg + "（已回填到制作页JSON）")
        holder.after_change = after_change
        self.edit_source(holder, 0)

    def _generated_from_text(self):
        text = self.make_json.get("1.0", "end").strip()
        if not text:
            return None
        items = parse_sources_text(text)
        return items[0] if items else None

    def save_generated(self):
        try:
            source = self._generated_from_text()
        except Exception as e:
            messagebox.showerror("JSON有误", str(e))
            return
        if not source:
            self.set_status("先生成书源")
            return
        lib_urls = {norm_url(s.get("bookSourceUrl")): i
                    for i, s in enumerate(self.lib_sources)
                    if norm_url(s.get("bookSourceUrl"))}
        k = norm_url(source.get("bookSourceUrl"))
        if k and k in lib_urls:
            if not messagebox.askyesno(
                    "书源库已有同URL书源",
                    "覆盖更新库中同URL书源？"):
                return
            self.lib_sources[lib_urls[k]] = source
            msg = "已覆盖更新书源库中的同URL书源"
        else:
            self.lib_sources.append(source)
            msg = f"已保存到书源库（共 {len(self.lib_sources)} 个）"
        self.save_library()
        self.recompute_dups()
        self.lib_panel.refresh()
        self.update_stats()
        self.set_status(msg)

    def export_generated(self):
        try:
            source = self._generated_from_text()
        except Exception as e:
            messagebox.showerror("JSON有误", str(e))
            return
        if not source:
            self.set_status("先生成书源")
            return
        path = filedialog.asksaveasfilename(
            title="导出书源JSON", defaultextension=".json",
            initialfile=f"{source.get('bookSourceName', 'bookSource')}"
                        ".json",
            filetypes=[("JSON文件", "*.json")])
        if path:
            save_json_file(path, [source])
            self.set_status(f"已导出到 {path}")

    # ---------- 单条编辑 ----------
    def _explore_editor(self, parent, val):
        """发现地址列表编辑：每行一个分类（名称+地址），可增删。
        解析JSON数组/旧格式(名称::地址，含无地址的分组标题行)；
        @js/<js>等无法解析时退回文本框。条目里的 style 等额外字段
        原样保留；列表在切换到发现页签时才构建（几百条分类时
        打开编辑框不卡），未构建就保存时原值不动。"""
        entries, raw = [], None
        v = (val or "").strip() if isinstance(val, str) else val
        if isinstance(v, list):
            if all(isinstance(e, dict) for e in v):
                entries = copy.deepcopy(v)
            else:
                raw = json.dumps(v, ensure_ascii=False)
        elif v:
            try:
                data = json.loads(v)
                if isinstance(data, list) and all(
                        isinstance(e, dict) for e in data):
                    entries = data
                else:
                    raw = v
            except Exception:
                lines = [ln.strip() for ln in v.splitlines()
                         if ln.strip()]
                if (lines and "<js>" not in v
                        and not v.startswith("@js")
                        and any("::" in ln for ln in lines)):
                    for ln in lines:
                        if "::" in ln:
                            t, u = ln.split("::", 1)
                            entries.append({"title": t.strip(),
                                            "url": u.strip()})
                        else:  # 分组标题行，如「分  类」
                            entries.append({"title": ln, "url": ""})
                else:
                    raw = v
        frame = tk.Frame(parent, bg=BG_PANEL)
        if raw is not None:
            txt = tk.Text(frame, bg=BG_INPUT, fg=TEXT,
                          font=(FONT, 10), relief="flat", wrap="word",
                          height=6, insertbackground=TEXT)
            txt.pack(fill="x")
            txt.insert("1.0", raw)
            frame._get_value = lambda: (
                val if txt.get("1.0", "end").strip() == raw
                else txt.get("1.0", "end").strip())
            frame._ensure_built = lambda: None
            return frame
        rows = []
        state = {"built": False}
        hint = self.label(
            frame, f"{len(entries)} 个分类，切换到发现页签时加载",
            muted=True, size=9)
        hint.pack(anchor="w", pady=4)

        def build():
            if state["built"]:
                return
            state["built"] = True
            hint.destroy()
            rows_frame = tk.Frame(frame, bg=BG_PANEL)
            rows_frame.pack(fill="x")

            def add_row(orig=None):
                orig = orig or {}
                r = tk.Frame(rows_frame, bg=BG_PANEL)
                r.pack(fill="x", pady=2)
                t_ent = self.entry(r, width=18)
                t_ent.pack(side="left", padx=(0, 6))
                title = orig.get("title", orig.get("name", ""))
                if title:
                    t_ent.insert(0, str(title))
                u_ent = self.entry(r, width=52)
                u_ent.pack(side="left", fill="x", expand=True,
                           padx=(0, 6))
                if orig.get("url"):
                    u_ent.insert(0, str(orig["url"]))
                pair = (t_ent, u_ent, orig)
                rows.append(pair)
                RoundedButton(r, "删除",
                              lambda: (rows.remove(pair), r.destroy()),
                              font_size=9, padx=10, height=28,
                              radius=8).pack(side="left")
            for e in entries:
                add_row(e)
            if not entries:
                add_row()
            RoundedButton(frame, "+ 添加分类", lambda: add_row(),
                          font_size=9, padx=12, height=28,
                          radius=8).pack(anchor="w", pady=(4, 2))

        def get_value():
            if not state["built"]:
                return copy.deepcopy(val) if val is not None else ""
            out = []
            for t, u, orig in rows:
                # title 不 strip：分组标题常用全角空格排版
                title, url = t.get(), u.get().strip()
                if not title.strip() and not url and not orig:
                    continue
                entry = copy.deepcopy(orig)
                key = ("name" if "name" in orig
                       and "title" not in orig else "title")
                entry[key] = title
                # url未改动时原样（占位条目url可能是单个空格）
                entry["url"] = u.get() if u.get() == \
                    orig.get("url") else url
                out.append(entry)
            if out == entries and isinstance(val, list):
                return copy.deepcopy(val)
            if out == entries and isinstance(val, str) \
                    and val.strip().startswith("["):
                return val    # 未改动：原样返回，不重排JSON
            return json.dumps(out, ensure_ascii=False) if out else ""
        frame._get_value = get_value
        frame._ensure_built = build
        return frame

    def debug_dialog(self, src):
        dlg = tk.Toplevel(self.root)
        apply_dark_titlebar(dlg)
        dlg.title(f"调试源 - {src.get('bookSourceName', '')}")
        dlg.geometry("820x640")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        bar = tk.Frame(dlg, bg=BG)
        bar.pack(fill="x", padx=14, pady=10)
        self.label(bar, "搜索关键词", bold=True).pack(side="left")
        kw = self.entry(bar, width=20)
        kw.pack(side="left", padx=6)
        _rs = src.get("ruleSearch")
        kw.insert(0, (_rs.get("checkKeyWord")
                       if isinstance(_rs, dict) else None)
                  or "我的")
        box = self.rounded_box(dlg, expand=True)
        txt = tk.Text(box, bg=BG_INPUT, fg=TEXT, font=(FONT, 10),
                      relief="flat", wrap="word",
                      insertbackground=TEXT)
        txt.pack(fill="both", expand=True, pady=6)

        def run():
            txt.delete("1.0", "end")
            keyword = kw.get().strip() or "我的"
            def log(line):
                self.result_q.put(("debug_log", txt, line))
            def work():
                try:
                    debug_source(copy.deepcopy(src), keyword, log=log)
                except Exception as e:
                    log(f"调试失败：{type(e).__name__} {e}")
            threading.Thread(target=work, daemon=True).start()
        RoundedButton(bar, "开始调试", run, primary=True).pack(
            side="left", padx=6)
        self.help_btn(bar, "调试源",
                      "本地全链路调试：搜索→发现→详情→目录→正文，"
                      "逐步输出每步取到的数据，和阅读里调试源"
                      "效果一致，不需要手机开Web服务。规则含JS时"
                      "用内置QuickJS引擎执行。").pack(side="left")
        run()

    def show_help(self, title, text):
        dlg = tk.Toplevel(self.root)
        apply_dark_titlebar(dlg)
        dlg.title(title)
        dlg.geometry("560x420")
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        box = self.rounded_box(dlg, expand=True)
        txt = tk.Text(box, bg=BG_INPUT, fg=TEXT, font=(FONT, 11),
                      relief="flat", wrap="word")
        txt.pack(fill="both", expand=True, pady=6)
        txt.insert("1.0", text)
        txt.configure(state="disabled")
        RoundedButton(dlg, "知道了", dlg.destroy,
                      primary=True).pack(pady=10)
        dlg.grab_set()

    def help_btn(self, parent, title, text):
        b = RoundedButton(parent, "？",
                          lambda: self.show_help(title, text),
                          font_size=10, padx=8, height=26, radius=13)
        return b

    def edit_source(self, panel, idx):
        # 开关缺省值（与阅读一致）：启用类默认开，按钮/监听默认关
        CHECK_DEFAULTS = {"enabled": True, "enabledExplore": True,
                          "enabledCookieJar": True,
                          "customButton": False,
                          "eventListener": False}
        is_new = idx is None
        working = copy.deepcopy(panel.sources[idx]) if not is_new else {
            "bookSourceName": "", "bookSourceUrl": "",
            "bookSourceGroup": "", "bookSourceType": 0,
            "enabled": True, "enabledExplore": True,
            "enabledCookieJar": True, "searchUrl": "",
            "ruleSearch": {}, "ruleExplore": {}, "ruleBookInfo": {},
            "ruleToc": {}, "ruleContent": {}}
        dlg = tk.Toplevel(self.root)
        apply_dark_titlebar(dlg)
        dlg.title(("新增书源" if is_new else
                   f"编辑书源 - {working.get('bookSourceName', '')}"))
        dlg.geometry("980x760")
        dlg.minsize(820, 600)
        dlg.configure(bg=BG)
        dlg.transient(self.root)
        # 页签按钮
        tabbar = tk.Frame(dlg, bg=BG)
        tabbar.pack(fill="x", padx=14, pady=(10, 2))
        frames, tab_btns, widgets = {}, {}, {}
        container = tk.Frame(dlg, bg=BG)
        container.pack(fill="both", expand=True)
        group_values = panel.ordered_groups()

        def show_tab(name):
            for f in frames.values():
                f.pack_forget()
            frames[name].pack(fill="both", expand=True)
            for tab_name, fields in EDIT_FIELDS:
                if tab_name == name:
                    for _label, path, kind in fields:
                        if kind == "explore" and path in widgets:
                            widgets[path][1]._ensure_built()
            for k, b in tab_btns.items():
                b.set_primary(k == name)
        for tab_name, fields in EDIT_FIELDS + [("JSON", [])]:
            b = RoundedButton(tabbar, tab_name,
                              lambda n=tab_name: show_tab(n),
                              font_size=10, padx=18, height=34, radius=10)
            b.pack(side="left", padx=(0, 6))
            tab_btns[tab_name] = b
            frame = tk.Frame(container, bg=BG)
            frames[tab_name] = frame
            if tab_name == "JSON":
                inner = self.rounded_box(frame, expand=True)
                self.label(inner, "完整书源JSON（未知字段原样保留；"
                           "改完点「应用JSON」再保存）",
                           muted=True, size=9).pack(anchor="w")
                txt = tk.Text(inner, bg=BG_INPUT, fg=TEXT,
                              font=("Consolas", 10), relief="flat",
                              insertbackground=TEXT, wrap="none")
                txt.pack(fill="both", expand=True, pady=6)
                txt.insert("1.0", json.dumps(working, ensure_ascii=False,
                                             indent=2))
                widgets["__json__"] = txt
                self.help_btn(
                    inner, "JSON页签",
                    "完整书源JSON，可直接改任意字段，未知字段原样保留。"
                    "改完点底部「应用JSON」再保存；或直接点保存，"
                    "JSON与表单不一致时以JSON为准。").pack(
                    anchor="e", pady=2)
                continue
            # 可滚动表单
            canvas = tk.Canvas(frame, bg=BG, highlightthickness=0, bd=0)
            vsb = RoundedScrollbar(frame, orient="vertical",
                                   command=canvas.yview, bg=BG)
            canvas.configure(yscrollcommand=vsb.set)
            canvas.pack(side="left", fill="both", expand=True)
            vsb.pack(side="right", fill="y")
            inner = tk.Frame(canvas, bg=BG)
            win = canvas.create_window((0, 0), window=inner, anchor="nw")
            inner.bind("<Configure>", lambda e, c=canvas: c.configure(
                scrollregion=c.bbox("all")))
            canvas.bind("<Configure>",
                        lambda e, c=canvas, w=win:
                        c.itemconfigure(w, width=e.width))
            canvas.bind("<MouseWheel>",
                        lambda e, c=canvas: c.yview_scroll(
                            int(-e.delta / 40) or -1, "units"))
            box = RoundedPanel(inner)  # expand_inner=True 会让面板高度塌陷为10，表单不可见
            box.pack(fill="x", padx=14, pady=8)
            form = box.inner
            form.columnconfigure(1, weight=1)
            row = 0
            for label, path, kind in fields:
                self.label(form, label, bold=True, size=9).grid(
                    row=row, column=0, sticky="w", padx=(2, 10), pady=4)
                val = get_path(working, path)
                if kind == "explore":
                    w = self._explore_editor(form, val)
                    w.grid(row=row, column=1, sticky="ew", pady=4)
                elif kind == "text":
                    w = tk.Text(form, bg=BG_INPUT, fg=TEXT,
                                font=(FONT, 10), relief="flat",
                                insertbackground=TEXT, wrap="word",
                                height=4)
                    if isinstance(val, (dict, list)):
                        w.insert("1.0", json.dumps(val,
                                                   ensure_ascii=False,
                                                   indent=2))
                    elif val:
                        w.insert("1.0", str(val))
                    w.grid(row=row, column=1, sticky="ew", pady=4)
                elif kind == "check":
                    # 缺省开关按阅读默认显示（enabled等默认开），
                    # 不能一打开编辑框就变关
                    if val is None:
                        init = CHECK_DEFAULTS.get(path, False)
                    elif isinstance(val, str):
                        init = val.strip().lower() not in (
                            "false", "0", "no", "")
                    else:
                        init = bool(val)
                    var = tk.BooleanVar(value=init)
                    w = tk.Checkbutton(
                        form, variable=var, bg=BG_PANEL, fg=TEXT,
                        selectcolor=BG_INPUT, activebackground=BG_PANEL,
                        activeforeground=TEXT, relief="flat")
                    w._var = var
                    w.grid(row=row, column=1, sticky="w", pady=4)
                elif kind == "type":
                    var = tk.StringVar(
                        value=TYPE_TEXT.get(_source_type(working),
                                            "文本"))
                    w = ttk.Combobox(form, width=12, state="readonly",
                                     textvariable=var,
                                     values=list(TYPE_TEXT.values()),
                                     style="Dark.TCombobox")
                    w._var = var
                    w.grid(row=row, column=1, sticky="w", pady=4)
                elif kind == "group":
                    var = tk.StringVar(value=_as_str(val))
                    w = ttk.Combobox(form, width=40, textvariable=var,
                                     values=group_values,
                                     style="Dark.TCombobox")
                    w._var = var
                    w.grid(row=row, column=1, sticky="ew", pady=4)
                else:
                    w = self.entry(form, width=72)
                    if val not in (None, ""):
                        w.insert(0, str(val))
                    w.grid(row=row, column=1, sticky="ew", pady=4)
                widgets[path] = (kind, w)
                self.help_btn(form, label,
                              field_help(path)).grid(
                    row=row, column=2, sticky="w", padx=(6, 2),
                    pady=4)
                row += 1
        show_tab("基础")
        bot = tk.Frame(dlg, bg=BG)
        bot.pack(fill="x", padx=14, pady=10)
        self.label(bot, "保存只改表单字段，未知字段原样保留",
                   muted=True, size=9).pack(side="left")

        json_applied = [False]

        def apply_json():
            nonlocal working
            try:
                data = json.loads(widgets["__json__"].get("1.0", "end"))
                if isinstance(data, list):
                    data = data[0]
                if not isinstance(data, dict):
                    raise ValueError("JSON必须是书源对象")
                working = data
                json_applied[0] = True
                self.set_status("JSON已应用，保存后生效"
                                "（表单页签仍显示旧值）")
                messagebox.showinfo("已应用", "JSON已应用，点保存生效。")
            except Exception as e:
                messagebox.showerror("JSON有误", str(e))

        def collect():
            # 未改动的字段原样保留：空字符串不删、缺省开关不写False、
            # 字典/列表字段不转JSON字符串、缺失的规则组不建空对象。
            # 打开编辑框直接保存应与原书源完全一致。
            out = copy.deepcopy(working)
            for tab_name, fields in EDIT_FIELDS:
                for label, path, kind in fields:
                    _k, w = widgets[path]
                    orig = get_path(working, path)
                    if kind == "explore":
                        v = w._get_value()
                        if v != orig and not (v == "" and
                                              orig in (None, "")):
                            set_path(out, path, v)
                    elif kind == "text":
                        # end-1c 只去掉Text控件自带末尾换行，
                        # 不strip：注释/规则首尾空白可能是有意的
                        v = w.get("1.0", "end-1c")
                        if isinstance(orig, (dict, list)):
                            try:
                                if json.loads(v) == orig:
                                    continue
                            except Exception:
                                pass
                        if v == orig or (not v.strip() and
                                         orig in (None, "")):
                            continue
                        if path in ("homepageModules", "ruleReview") and v.strip():
                            try:
                                set_path(out, path, json.loads(v))
                                continue
                            except Exception:
                                pass
                        set_path(out, path, v)
                    elif kind == "check":
                        v = bool(w._var.get())
                        if path not in working and \
                                v == CHECK_DEFAULTS.get(path, False):
                            continue
                        if isinstance(orig, bool) and v == orig:
                            continue
                        set_path(out, path, v)
                    elif kind == "type":
                        rev = {v: k for k, v in TYPE_TEXT.items()}
                        v = rev.get(w._var.get(), 0)
                        if path not in working and v == 0:
                            continue
                        if orig == v:
                            continue
                        set_path(out, path, v)
                    elif kind == "group":
                        v = w._var.get().strip()
                        if v == orig or (isinstance(orig, str)
                                         and v == orig.strip()) or \
                                (v == "" and orig in (None, "")):
                            continue
                        set_path(out, path, v)
                    else:
                        # 规则首尾空白可能有语义（如 ## 后空格替换），
                        # 不strip，精确比较
                        v = w.get()
                        if v == orig or (not v.strip() and
                                         orig in (None, "")):
                            continue
                        if orig is not None and \
                                not isinstance(orig, str) and \
                                str(orig) == v:
                            continue
                        set_path(out, path, v)
            return out

        def save():
            # 若JSON页签被改过且与working不一致，优先用JSON
            try:
                json_data = json.loads(
                    widgets["__json__"].get("1.0", "end"))
                if isinstance(json_data, list):
                    json_data = json_data[0]
            except Exception:
                json_data = None
            if json_applied[0]:
                out = copy.deepcopy(working)
            elif json_data is not None and json_data != working:
                if not isinstance(json_data, dict):
                    messagebox.showerror("JSON有误",
                                         "JSON必须是书源对象")
                    return
                out = json_data
            else:
                out = collect()
            if not out.get("bookSourceName") or \
                    not out.get("bookSourceUrl"):
                messagebox.showerror("缺少必填项",
                                     "书源名称和书源URL不能为空")
                return
            if is_new:
                panel.sources.append(out)
            else:
                old_key = src_key(panel.sources[idx])
                panel.sources[idx] = out
                new_key = src_key(out)
                if old_key != new_key and old_key in self.status:
                    # 改名/改URL后校验结果跟随迁移
                    self.status[new_key] = self.status.pop(old_key)
                    save_json_file(STATUS_PATH, self.status)
            dlg.destroy()
            panel.after_change(
                f"书源「{out.get('bookSourceName')}」已保存")

        RoundedButton(bot, "调试源",
                      lambda: self.debug_dialog(collect())).pack(
            side="right", padx=4)
        RoundedButton(bot, "应用JSON", apply_json).pack(side="right",
                                                        padx=4)
        RoundedButton(bot, "取消", dlg.destroy).pack(side="right",
                                                     padx=4)
        RoundedButton(bot, "保存", save, primary=True).pack(
            side="right", padx=4)
        dlg.grab_set()


def main():
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    import multiprocessing as _mp
    _mp.freeze_support()   # PyInstaller打包后子进程检验需要
    main()
