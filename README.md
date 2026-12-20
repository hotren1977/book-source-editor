# 阅读书源编辑器

Windows 桌面软件，界面风格与「IPTV管理」完全一致（深色电视墙配色、
圆角控件、统计卡片、分组 chips、卡片墙/列表双视图、拖拽排序）。

## 运行

```bat
pip install requests quickjs pycryptodome
python source_editor.py
```

打包 EXE：

```bat
pip install requests quickjs pycryptodome pyinstaller
pyinstaller --onefile --windowed --name SourceEditor source_editor.py
```

运行目录带 `data/` 文件夹（与 exe 同级）。`data/sources.json` 是书源库，
已预置你现有的 763 个书源；`data/status.json` 保存有效性检验结果；
`data/settings.json` 保存列表列宽。

## 三个页签

### 书源库
- 分组管理：chips 新增/双击改名/右键删除/拖拽排序，卡片拖到分组
  标签上跨组移动（多分组源按 `,` 分隔，chips 按单个分组筛选）
- 排序管理：卡片拖拽（幽灵跟随+滑动让位）、列表行拖拽，顺序写入
  `customOrder`
- 单条编辑：双击卡片/列表行，基础/搜索/发现/详情/目录/正文/其他/
  JSON 八页签；只改表单字段，未知字段原样保留
- 查重：按规范化书源URL判定（含尾斜杠差异），可一键每组保留首个
- 有效性检验：并发真实执行搜索请求并用规则取数验证（支持
  Default/CSS/JSONPath 子集、GET/POST、GBK）；含 JS/webView 的源
  标记「需JS判定」，不误判失效
- 导出JSON（全部/选中），格式可直接导入阅读/轻悦时光

### 书源制作
输入小说站首页网址 + 搜索关键词，自动分析搜索表单（GET/POST、
隐藏参数、GBK）→ 搜索结果列表 → 详情 → 目录（含倒序检测）→
正文，生成阅读3.0书源并逐步自验证，日志实时显示。生成结果可
直接改 JSON，再保存到书源库（同URL提示覆盖）或导出。
适用于有搜索表单的传统 HTML 站点；JS 渲染/验证码/登录站生成后
需在书源库手动补规则。

### 书源导入
- 导入本地 JSON / 在线地址（支持 `legado://import/...?src=` 拆包）
- 与书源库相同的分组/排序/编辑/查重/有效性检验
- 「与书源库查重」单独标记与库重复项
- 合并选中到书源库（重复时可选覆盖/跳过）、合并全部非重复

## 说明

- 有效性检验只判定静态可达性：JS 源、需登录/验证码的源会显示
  「需JS判定」或失效，以轻悦时光内实际使用为准。
- 书源库文件可手动编辑，结构为
  `{"group_order": [...], "sources": [...]}`。
