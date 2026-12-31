#!/usr/bin/env python3
"""Typeset the two main arguments and the sextic supplement.

Run with --output PATH.pdf. Add --brief for the two-page reading copy.
Needs XeLaTeX, Noto Serif/Sans CJK SC,
TeX Gyre, newpxmath, reportlab and pymupdf. The arithmetic does not
depend on any of these. Markup is limited to that of the notes here.
"""
import argparse
from io import BytesIO
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

import pymupdf
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parent
UP = 'https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10'
BASE = '5d6a418b321eae0690c1b947f3ef89780df9434c'

PARTS = [
    ('提要', 'ABSTRACTS', [
        ('issue-1', '六次端点的严格次数差'),
        ('issue-2', '十次分配的两组排除')]),
    ('六次端点与上段', 'THE SEXTIC CASE', [
        ('e6', '端点与整个上段'),
        ('e6-abc', '只用整数 abc 的端点间距'),
        ('e6-13', '全区间的 13 行与三重零点'),
        ('e6-binary', '加权的特征二余式'),
        ('e6-pure', '纯 Z 两份行的递降'),
        ('e6-spacing', '纯行间距与移位'),
        ('e6-core', '丰度积的分母与外部费用')]),
    ('十次的单行双份分配', 'THE DECIC CASE', [
        ('e10-abc', '整数界与五个必要区间'),
        ('e10-supplier', '第二个整数界与外部供给者'),
        ('e10-balance', 'A 非常数与双收的重根余额'),
        ('e10-qq', '双收的四项与二进界'),
        ('e10-angles', '任一外部列的两列投影'),
        ('e10-binary', '排除 q 范数大'),
        ('e10-caps', '特征二递降与共同界'),
        ('e10-reduction', '十九项 QE 的共同归约'),
        ('e10-zero', '零份情形的移位和费用'),
        ('e10-backup', '备用 · 十九项的十一进归约'),
        ('e10-one', '十一进分盘的单一不等式'),
        ('e10-disks', '十一进分盘与局部工具')]),
    ('六次下段与五进分盘', 'LOWER INTERVAL', [
        ('e6-small-cost', '小代价的两行表'),
        ('e6-single-high', '单极点与较大的 Q'),
        ('e6-31', '单极点的 31 行'),
        ('e6-five', '特征五插值'),
        ('e6-five-unit', '五进单位范数下的递降'),
        ('e6-five-disks', '五进选盘及 V 的支出'),
        ('e6-laurent', '实际二进圆的严格上界'),
        ('e6-five-two', '双极点的两种五进情形')]),
    ('两题的入口与双极点', 'COMMON INPUTS', [
        ('curve', '共同曲线与扩充'),
        ('e6-source', '六次的交叉和来源'),
        ('e6-gcd', '六次共根界和上段来源'),
        ('e10-source', '十次两份 Z 的来源'),
        ('e6-paths', '供给路径上的相对曲线'),
        ('e6-ancestors', '全部来源与五进斜率'),
        ('two', '实际二进圆的单位范数'),
        ('three', '三进重数与十次双极点')])
]
CHAPTERS = {slug for _, _, part in PARTS for slug, _ in part}

PRE = r"""\documentclass[11pt]{article}
\usepackage[paperwidth=172mm,paperheight=245mm,top=17mm,bottom=17mm,left=15mm,right=15mm]{geometry}
\usepackage{amsmath,amssymb,graphicx,xcolor,booktabs,needspace}
\usepackage{newpxmath}
\usepackage[no-math]{fontspec}
\usepackage{xeCJK}
\setmainfont{texgyrepagella}[
 Extension=.otf,UprightFont=*-regular,BoldFont=*-bold,ItalicFont=*-italic,BoldItalicFont=*-bolditalic]
\setsansfont{texgyreheros}[
 Extension=.otf,UprightFont=*-regular,BoldFont=*-bold,ItalicFont=*-italic,BoldItalicFont=*-bolditalic]
\setmonofont{texgyrecursor-regular.otf}[Scale=0.90]
\setCJKmonofont{Noto Sans CJK SC}
\setCJKmainfont{Noto Serif CJK SC}[BoldFont=Noto Serif CJK SC Bold]
\setCJKsansfont{Noto Sans CJK SC}[BoldFont=Noto Sans CJK SC Bold]
\definecolor{ink}{HTML}{192D3D}
\definecolor{ocean}{HTML}{006D67}
\definecolor{ash}{HTML}{566B7E}
\definecolor{blue}{HTML}{125D8E}
\definecolor{rulecol}{HTML}{B2C9C7}
\usepackage[unicode,colorlinks,linkcolor=ocean,urlcolor=blue,pdfborder={0 0 0},
 pdftitle={奇完全数的根基上界 · 六次端点与十次分配},pdfsubject={两个局部问题的条件性证明稿},
 pdfauthor={Research notes},bookmarksopen=true,bookmarksopenlevel=0]{hyperref}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4.25pt plus 0.5pt minus 0.5pt}
\setlength{\emergencystretch}{3em}
\pagestyle{empty}
\raggedbottom
\widowpenalty=6000
\clubpenalty=6000
\setlength{\abovedisplayskip}{5.5pt plus 1pt minus 1pt}
\setlength{\belowdisplayskip}{5.5pt plus 1pt minus 1pt}
\setlength{\abovedisplayshortskip}{3.5pt}
\setlength{\belowdisplayshortskip}{4pt}
\newsavebox{\formulabox}
\newcommand{\formula}[3]{%
 \sbox{\formulabox}{$\displaystyle #2$}%
 \begin{equation*}%
 \ifdim\wd\formulabox>#1\linewidth
  \typeout{RESIZED \the\wd\formulabox\space on page \thepage\space at line \the\inputlineno}%
  \resizebox{#1\linewidth}{!}{\usebox{\formulabox}}%
 \else\usebox{\formulabox}\fi
 #3\end{equation*}}
\newcommand{\roof}[1]{{\color{ocean}\sffamily\bfseries\fontsize{9.5}{12}\selectfont #1\par}}
\newcommand{\heading}[1]{{\sffamily\bfseries\color{ink}\fontsize{18}{25}\selectfont #1\par}\nobreak
  \vspace{1pt}{\color{rulecol}\hrule height 0.55pt}\nobreak\vspace{6pt}}
\newcommand{\sect}[1]{\par\Needspace{4.6\baselineskip}\vspace{5pt}%
 {\sffamily\bfseries\color{ocean}\fontsize{13.2}{18.5}\selectfont #1\par}\nobreak}
\newcommand{\subsect}[1]{\par\Needspace{3.8\baselineskip}\vspace{2pt}%
 {\sffamily\bfseries\color{ink}\fontsize{11.4}{16}\selectfont #1\par}\nobreak}
\newcommand{\jump}[3]{\noindent\hyperlink{#1}{{\sffamily\bfseries #2}\enspace
 \textcolor{ink}{#3}\nobreak\hfill\textcolor{ash}{\pageref*{#1}}}\par}
\newcommand{\bodytext}{\fontsize{10.5}{16.3}\selectfont}
\newcommand{\thinrule}{\par\vspace{4pt}{\color{rulecol}\hrule height 0.55pt}\par\vspace{4pt}}
\begin{document}
\bodytext
\color{ink}
"""

COVER = r"""\pdfbookmark[0]{结论与范围}{front}
\hypertarget{front}{}\vspace*{8mm}
{\sffamily\bfseries\color{ocean}\fontsize{10}{12}\selectfont
NUMBER THEORY\ \ / \ \ RESEARCH NOTES\hfill 2026.12.31\par}
\vspace{7mm}
{\sffamily\bfseries\fontsize{25}{35}\selectfont 奇完全数的根基上界\par}
{\sffamily\color{ash}\fontsize{15}{23}\selectfont 六次端点与十次单行双份分配\par}
\vspace{5mm}
{\color{ocean}\hrule height 1.25pt}
\vspace{5mm}
\roof{01\quad 六次分支\qquad $e=6,\quad \nu=1,\quad g=0,\quad h=3$}
{\fontsize{13.4}{20.5}\selectfont
在 $R=17/15$，若有 $13$ 行，就有 $v<49/45$。另一个论证把整个分配的上界降到 $R\le1$。\par}
\hyperlink{issue-1}{端点短证}\quad\hyperlink{e6-abc}{只用整数 abc}\quad\hyperlink{e6-13}{全区间的 $13$ 行}\quad\hyperlink{e6}{上段论证}\quad\href{UPSTREAM/issues/1}{原问题 1}\par
\vspace{4mm}
\roof{02\quad 十次分支\qquad $e=10,\quad 5R>11,\quad g=2,\quad K_Z=\lambda=h=0$}
{\fontsize{13.4}{20.5}\selectfont
同一条 $H^2$ 给 $Z$ 两份时，候选证明覆盖入口表的全部 23 个未决标签，其中 QQ 有 4 项，QE 有 19 项。\par}
\hyperlink{issue-2}{推导提要}\quad\hyperlink{e10-abc}{整数界}\quad\hyperlink{e10-supplier}{兼供限制}\quad\hyperlink{e10-qq}{QQ}\quad\hyperlink{e10-reduction}{QE}
\quad\href{UPSTREAM/issues/2}{原问题 2}\par
\vspace{5mm}\thinrule
{\sffamily\bfseries 适用条件}\par
原问题取奇完全数 $N$，假定 $3\nmid N$ 且 $\operatorname{rad}(N)^2\ge N$。用 $W$ 表示指定的六次或十次素数底数。记 $[X]=\lim\log X/\log W$，$R=[Z]$，六次分支中 $v=6-[p]-R$。\par
假设整数 abc、截断 Vojta 和项目的前置归约成立。只讨论指定的无穷反例子列。有限例外、其他分配和整个根基不等式仍需另证。\par
{\sffamily\bfseries 复核范围}\par
工作稿供逐步复核。计算检查只覆盖指定的有限运算。若截断 Vojta 适用于任意固定维数，\hyperlink{e6-ancestors}{补充研究}进一步排除上述六次分配的全部区间，另有\hyperlink{curve}{曲线归约}和\hyperlink{three}{十次双极点}的推导。\par
\vfill
\hyperlink{contents}{目录及页码}\hfill\hyperlink{verification}{原稿版本与复算方法}\par
"""

END = r"""\clearpage
\pdfbookmark[0]{原稿版本与复算方法}{ver}
\hypertarget{verification}{}\label{verification}
\roof{SOURCES\quad /\quad VERIFICATION}
\heading{原稿版本与复算方法}
\sect{上游输入}
本稿以 \href{UPSTREAM/tree/REVISION}{公开仓库} 的以下提交为准。\par
\texttt{REVISION}\par
\href{UPSTREAM/blob/REVISION/README.md}{项目说明}\quad
\href{UPSTREAM/blob/REVISION/e6.md}{六次分稿}\quad
\href{UPSTREAM/blob/REVISION/e10.md}{十次分稿}\quad
\href{UPSTREAM/blob/REVISION/e10-labels.csv}{入口表}\par
工作稿沿用原作者的整数 abc、截断 Vojta 和前置归约。未另给证明的前置归约仍作为输入。文中青色链接指向本册，蓝色链接指向原稿、公开问题或外部文献。\par
\sect{入口表的对应}
\begin{center}\renewcommand{\arraystretch}{1.03}
\begin{tabular}{@{}llrl@{}}\toprule
来源 & $k$ & 项数 & $K$ 的全部取值\\ \midrule
QQ & 0 & 4 & $1,2,3,4$\\
QE & 0 & 5 & $0,1,2,3,4$\\
QE & 1 & 5 & $0,1,2,3,4$\\
QE & 2 & 4 & $0,1,2,3$\\
QE & 3 & 3 & $0,1,2$\\
QE & 4 & 2 & $0,1$\\\bottomrule
\end{tabular}\end{center}
\sect{精确复算}
在材料根目录用 Python 3.10 或更新版本执行以下命令。导出路径须为新文件。\par
{\ttfamily\small
python3 -B research/check.py -{}-export fresh.jsonl\par
python3 -B research/replay.py fresh.jsonl\par}
从 139 个编号中核对全部 23 个未决编号。另用有理数复算 1391 份线性证书，含补充篇和按 $k$ 分段的备用推导。程序不从正文自动提取不等式。\par
\sect{Lean 核验}
使用 Lean 和 Mathlib 4.36.0。核验范围为六次端点及丰度积的极限、四次供给者的三重零点界及 $13$ 行的盘内排除、十次的两个整数界、外部行限制、特征零入口、QQ 重根、有限树选盘和两条二进界、三行辐角的两组整数推断，以及 QQ 和 QE 的费用收尾。三十一条定理的命令和输入见 \texttt{research/README.md} 第 5.1 节。曲线归约另证。\par
\vfill\hyperlink{contents}{返回目录}\hfill\hyperlink{front}{返回首页}\par
\end{document}
"""


def plain(s):
    escapes = {'&': r'\&', '%': r'\%', '#': r'\#', '_': r'\_', '~': r'\textasciitilde{}',
               '{': r'\{', '}': r'\}', '　': r'\enspace '}
    return ''.join(escapes.get(ch, ch) for ch in s)


def link(target, caption):
    if target.startswith('../'):
        target = f'{UP}/blob/{BASE}/' + target[3:]
    if target.startswith('https://'):
        return r'\href{' + target + '}{' + inline(caption) + '}'
    if target.endswith(('.py', '.lean')):
        return r'\hyperlink{verification}{' + inline(caption) + '}'
    if target.removesuffix('.md') not in CHAPTERS:
        raise ValueError(target)
    return r'\hyperlink{' + target[:-3] + '}{' + inline(caption) + '}'


TOKEN = re.compile(r'(\*\*[^*]+?\*\*|\[[^][]+\]\([^\s)]+\)|\$[^$]+\$|`[^`]+`)')


def inline(s):
    result = []
    for j, a in enumerate(TOKEN.split(s)):
        if j % 2 == 0:
            if '$' in a or '`' in a:
                raise ValueError(a)
            result.append(plain(a))
        elif a.startswith('$'):
            # GitHub's backtick form protects subscripts from Markdown emphasis.
            result.append('$' + a[2:-2] + '$' if a.startswith('$`') and a.endswith('`$') else a)
        elif a.startswith('**'):
            result.append(r'{\sffamily\bfseries ' + inline(a[2:-2]) + '}')
        elif a.startswith('`'):
            result.append(r'\texttt{' + plain(a[1:-1]) + '}')
        else:
            caption, target = a[1:-1].split('](')
            result.append(link(target, caption))
    return ''.join(result)


def formula(s):
    tags = re.findall(r'\\tag\{([^{}]+)\}', s)
    if len(tags) > 1:
        raise ValueError(s)
    body = re.sub(r'\\tag\{([^{}]+)\}', '', s).strip().replace('{split}', '{aligned}')
    tag = r'\tag{' + tags[0] + '}' if tags else ''
    width = '0.899' if tags else '0.996'
    return fr'\formula{{{width}}}{{{body}}}{{{tag}}}'


def markdown(slug, lines=None):
    if lines is None:
        lines = (ROOT / (slug + '.md')).read_text(encoding='utf-8').splitlines()
    title = re.sub(r'^# (Issue [12] · )?', '', lines[0])
    result = [r'\heading{' + inline(title) + '}']
    i = 1
    while i < len(lines):
        line = lines[i].strip()
        i += 1
        if not line:
            continue
        if line == '$$':
            eq = []
            while lines[i].strip() != '$$':
                eq.append(lines[i].strip())
                i += 1
            if result and result[-1].endswith(r'\par'):
                result[-1] = result[-1][:-4]
            result.append(formula('\n'.join(eq)) + r'\par')
            i += 1
        elif line == '~~~text':
            result.append(r'\begin{center}\small\ttfamily')
            while lines[i].strip() != '~~~':
                result.append(plain(lines[i].strip()) + r'\par')
                i += 1
            i += 1
            result.append(r'\end{center}')
        elif line.startswith('|'):
            ncols = len(line.strip('|').split('|'))
            fmt = 'c' * (ncols - 1) + 'l'
            result.append(r'\begin{center}\begin{tabular}{' + fmt + r'}\toprule')
            i -= 1
            while i < len(lines) and lines[i].strip().startswith('|'):
                row = lines[i].strip().strip('|').split('|')
                if len(row) != ncols:
                    raise ValueError(f"{slug}:{i + 1}: expected {ncols} columns")
                if all(set(col.strip()) <= set('-:') for col in row):
                    result.append(r'\midrule')
                else:
                    result.append(' & '.join(inline(x.strip()) for x in row) + r'\\')
                i += 1
            result.append(r'\bottomrule\end{tabular}\end{center}')
        elif line.startswith('## '):
            if ((slug in ('e6-spacing', 'e10-backup') and line.startswith('## 3.'))
                    or (slug == 'e6-13' and line.startswith('## 4.'))
                    or (slug == 'e10-supplier' and line.startswith('## 5.'))
                    or (slug == 'three' and line.startswith('## 2.'))):
                result.append(r'\newpage')
            result.append(r'\sect{' + inline(line[3:]) + '}')
        elif line.startswith('### '):
            result.append(r'\subsect{' + inline(line[4:]) + '}')
        elif match := re.match(r'(\*|[0-9]+\.)\s+(.+)', line):
            mark = r'\raisebox{0.15ex}{\scriptsize$\bullet$}' if match[1] == '*' else match[1]
            result.append(r'\hangindent=1.5em\hangafter=1\makebox[1.5em][l]{\color{ocean}\bfseries '
                          + mark + '}' + inline(match[2]) + r'\par')
        else:
            result.append(inline(line) + r'\par')
    return '\n'.join(result)


def document():
    toc = [r'\clearpage\pdfbookmark[0]{目录}{idx}\hypertarget{contents}{}',
           r'\roof{GUIDE\quad /\quad CONTENTS}\heading{目录}',
           r'A 为两份短答。B、C 为主证明。C10 至 C12 补充十一进方法。各篇独立编号。\par\vspace{1pt}',
           r'\noindent\begin{minipage}[t]{0.475\linewidth}\fontsize{10.5}{15.25}\selectfont\setlength{\parskip}{1.65pt}']
    pages = []
    for section, (group, english, items) in enumerate(PARTS):
        if section == 3:
            toc.append(r'\end{minipage}\hfill\begin{minipage}[t]{0.475\linewidth}\fontsize{10.5}{15.25}\selectfont\setlength{\parskip}{1.65pt}')
        toc.append(r'\vspace{6pt}{\sffamily\bfseries\color{ash} ' + group + r'}\par')
        for j, (slug, caption) in enumerate(items):
            number = 'ABCDE'[section] + str(j+1)
            toc.append(fr'\jump{{{slug}}}{{{number}}}{{{caption}}}')
            pages.append(r'\clearpage')
            pages.append(fr'\pdfbookmark[0]{{{number}  {caption}}}{{bm-{slug}}}')
            pages.append(fr'\hypertarget{{{slug}}}{{}}\label{{{slug}}}')
            pages.append(fr'\roof{{{number}\quad /\quad {group}}}')
            leading = {'issue-1': '15.40', 'issue-2': '14.3', 'e6-small-cost': '14.87', 'e6-core': '15.1', 'e10-supplier': '15.7', 'e6-gcd': '15.35', 'e10-qq': '15.95', 'e10-caps': '15.22', 'e10-binary': '14.96', 'e6-ancestors': '15.60'}.get(slug, '16.3')
            pages.append(r'{\fontsize{10.5}{' + leading + r'}\selectfont')
            pages.append(markdown(slug))
            pages.append(r'\par}')
    toc.append(r'\vspace{10pt}\jump{verification}{F}{原稿版本与复算方法}\end{minipage}\par')
    toc.append(r'\vspace{5pt}\thinrule{\sffamily\bfseries 两种读法}\par')
    toc.append(r'采用上游前置归约时，直接读 B、C。核对前置归约时，先读 E1 的共同曲线，再读 E2 至 E4 的来源与共根界。E5 至 E8 处理双极点，使用任意固定维数的截断 Vojta 猜想。\par')
    toc.append(r'\vfill{\small\color{ash}点击条目跳转，点击左下角 CONTENTS 返回目录。}\par')
    return '\n'.join([PRE, COVER, *toc, *pages, END]).replace('UPSTREAM', UP).replace('REVISION', BASE)


def brief_document():
    """The two independently shareable arguments, each with its own inputs."""
    lines = (ROOT / 'first-read.md').read_text(encoding='utf-8').splitlines()
    starts = [n for n, line in enumerate(lines) if line.startswith('## ')]
    if len(starts) != 2:
        raise ValueError('Expected two short proofs')
    head = PRE.replace('172mm,paperheight=245mm', '210mm,paperheight=297mm')
    head = head.replace('六次端点与十次分配', '两条独立的局部引理')
    result = [head]
    for i, (start, stop) in enumerate(zip(starts, [starts[1], len(lines)]), 1):
        title = lines[start].removeprefix('## ')
        if i == 2:
            result.append(r'\clearpage')
        result.append(fr'\pdfbookmark[0]{{问题 {i} · {title.split(" · ")[1]}}}{{short-{i}}}')
        result.append(fr'\roof{{奇完全数的根基上界 \quad /\quad 局部引理 \hfill ISSUE 0{i}}}')
        result.append(r'{\fontsize{10.8}{16.45}\selectfont')
        result.append(markdown('short', ['# ' + title, *lines[1:starts[0]], *lines[start+1:stop]]))
        result.append(r'\par}')
        result.append(r'\vfill\thinrule{\small\color{ash}条件性研究稿 \quad / \quad 上游版本 5d6a418'
                      + fr'\hfill\href{{{UP}/issues/{i}}}{{原问题 {i}}}}}\par')
    return '\n'.join([*result, r'\end{document}'])


def stationery(pdf, output, brief=False):
    """Overlay page furniture made in ReportLab. Retain TeX links and outlines."""
    doc = pymupdf.open(pdf)
    titles = doc.get_toc()
    if len(titles) != (2 if brief else len(CHAPTERS) + 3):
        raise ValueError(titles)
    if brief and (len(doc) != 2 or titles[1][2] != 2):
        raise ValueError(titles)
    width, height = doc[0].rect.width, doc[0].rect.height
    buffer = BytesIO()
    c = canvas.Canvas(buffer, pagesize=(width, height), invariant=1)
    margin = 15 * 72/25.4
    right = width - margin
    for n, page in enumerate(doc, 1):
        if brief:
            c.setFillColor(HexColor('#006D67'))
            c.rect(margin, height-32, 25, 2, fill=1, stroke=0)
        elif n > 1:
            title = next(title for level, title, p in reversed(titles) if p <= n)
            section = next((en for i, (_, en, _) in enumerate(PARTS)
                            if title.startswith('ABCDE'[i])), 'REFERENCE')
            c.setLineWidth(.55)
            c.setStrokeColor(HexColor('#C6D7D8'))
            c.line(margin, height-32, right, height-32)
            c.line(margin, 32, right, 32)
            c.setFillColor(HexColor('#0B6A65'))
            c.setFont('Helvetica-Bold', 7.8)
            c.drawString(margin, height-25, 'OPN     /     RADICAL BOUND')
            c.drawRightString(right, height-25, section)
            c.setFont('Helvetica', 8)
            c.setFillColor(HexColor('#566B7E'))
            c.drawString(margin, 19, 'CONTENTS')
            c.drawRightString(right, 19, f'{n:02d}    /    {len(doc):02d}')
        c.showPage()
    c.save()
    furniture = pymupdf.open(stream=buffer.getvalue(), filetype='pdf')
    for i in range(0 if brief else 1, len(doc)):
        page = doc[i]
        page.show_pdf_page(page.rect, furniture, i)
        if brief:
            continue
        page.insert_link({'kind': pymupdf.LINK_GOTO, 'page': 1, 'to': pymupdf.Point(0, 0),
                          'from': pymupdf.Rect(margin-4, height-33, margin+65, height-8)})
    doc.save(output, deflate=True, garbage=4)
    print(f'{len(doc)} pages, {len(titles)} outline entries. Wrote {output}')


def build(dest, folder, brief=False):
    folder.mkdir(parents=True, exist_ok=True)
    dest.parent.mkdir(parents=True, exist_ok=True)
    (folder / 'notes.tex').write_text(brief_document() if brief else document(), encoding='utf-8')
    for _ in range(2):
        with (folder / 'engine.txt').open('w') as log:
            run(['xelatex', '-no-shell-escape', '-interaction=nonstopmode',
                 '-halt-on-error', 'notes.tex'], cwd=folder, stdout=log, check=True)
    stationery(folder / 'notes.pdf', dest, brief)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--build', type=Path, help='retain TeX files in this directory')
    parser.add_argument('--brief', action='store_true', help='two self-contained issue notes')
    args = parser.parse_args()
    if args.build:
        build(args.output, args.build, args.brief)
    else:
        with TemporaryDirectory() as tmp:
            build(args.output, Path(tmp), args.brief)
