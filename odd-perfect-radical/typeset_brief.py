"""Build brief.pdf with the same tools and fonts as the previous paper."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "odd-perfect-e6-e10" / "research"))
from typeset import PRE, stationery

BASE = "https://github.com/gfhdhytghd/math/blob/main/odd-perfect-radical"
NON3 = "https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10"
DIV3 = "https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3"

BODY = r"""\newcommand{\refnote}[2]{\href{NOTES/#1.md}{#2}}
\pdfbookmark[0]{三不整除 N · 六次和十次分配}{nonthree}
\roof{奇完全数的根基上界\hfill 研究进展\quad 01 / 02}
\heading{三不整除 $N$ 时，哪些分配可以排除？}
设 $N$ 为奇完全数。目标是证明不同素因子的乘积 $\operatorname{rad}(N)<\sqrt N$。
反设 $\operatorname{rad}(N)^2\ge N$。欧拉素数 $q$ 恰好出现一次，只有一个素数底数 $p$ 满足
$q\mid\sigma(p^a)$，其中 $a=v_p(N)$。称 $X$ 给 $Y$ 的份数为 $v_Y(\sigma(X^{v_X(N)}))$。

\sect{无穷反例子列的限制}
按\href{TASK/issues/3}{原题第 3 号问题}的归约，取 $p^2,Z^4,W^e$ 恰好整除 $N$，$e=6$ 或 $10$。
记 $J=(1+Z+Z^2+Z^3+Z^4)/p$。
按题设接受整数 abc 和截断 Vojta 的预印本结论。

\textbf{六次与十次。}\refnote{common-curve}{共同曲线的论证}将 $W,Z,p,q$ 放到同一条有理曲线上。
在十次上段，\refnote{large-columns}{所有给 $Z$ 供份的底数}均可加入这条曲线。
T01 的三条单份和单条三份中，\refnote{t01-index}{给 $Z$ 供份的外部高次行}只能为四次或六次。

\textbf{十次上段。}T00 的\refnote{ten-double}{双极点情形}全部排除。
单极点还剩 $3+1,2+2,2+1+1$。在 \refnote{t20-source}{T20 全部编号}及 \refnote{t11-source}{T11 的两条单份}中，均有 $Z\nmid A$，因此 $G=A(q+1)$ 给 $Z$ 的份额都来自 $q+1$。
T20 还可用\refnote{t20-disks}{单极点的来源限制}、\refnote{t20-laurent}{双极点的等号条件}。两张表都使用\refnote{j-share}{从 $J$ 收份的整数余式}。

\begin{center}\renewcommand{\arraystretch}{1.2}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}lrrrrr@{}}
\toprule 表 & 总数 & 排除单极点 & 排除双极点 & 两者均排除 & 尚缺至少一种\\
\midrule T20 & 2,000 & 813 & 964 & 657 & 1,343\\
T11 & 6,707 & 333 & 1,152 & 250 & 6,457\\
\midrule 合计 & 8,707 & 1,146 & 2,116 & \textbf{907} & 7,800\\
\bottomrule
\end{tabular*}\end{center}

\textbf{范围。}这 907 个编号包括 450 个优先项和 457 个待证项。编号记录必要条件，不能按不同整数计数。无穷子列的排除仍允许有限例外。

\sect{逐个整数的限制}
\refnote{finite-core}{丰度积估计}给出 $N<2q^6$。同一条高次行给 $p$ 两份时得到\refnote{effective-repeat}{显式上界}。
该界远超可枚举范围。

F7a 取 $f(u)=Bz$ 和 $f(v)=Jz^2$，其中 $f(t)=t^2+t+1$。若 $u+v+1\equiv0\bmod z$，则\refnote{f7-opposite}{两个余式的消元}给出 $BJ<4.01z^{5/4}$。由 $z>10^{40}$，这个符号下 $\log_z(BJ)\ge1.266$ 的分配全部排除。

两条不同高次行各给一份时，\refnote{effective-pair}{曲线归约}仍留下例外集合与曲线上的整数。全称命题仍未解决。
\vfill\thinrule
\refnote{README}{研究目录}\hfill\href{NOTES/coverage.csv}{逐项覆盖表}\hfill\refnote{ten-ledger}{不等式证明}\hfill\href{NOTES/inventory.py}{复核程序}

\clearpage
\pdfbookmark[0]{三整除 N · 主指数、两份输入与 Pell 分配}{three}
\roof{奇完全数的根基上界\hfill 研究进展\quad 02 / 02}
\heading{三整除 $N$ 时，互供对子有何限制？}
沿用第 1 页反设和 $p,q,a$ 的记号。令 $f(z)=z^2+z+1$，$\nu=v_3(N)$。
平方底数指 $N$ 中指数恰为二的素数。令 $Y$ 为模三余一的平方底数集合。

\sect{B\quad 两条平方行各给一份}
\textbf{逐例结论。}设 $a=2$，两个不同平方底数 $s,t$ 满足
\[
     p\mid f(s),\qquad p\mid f(t),\qquad s\mid f(p).
\]
此时 $p,s$ 互供。由\refnote{three-mutual}{互供证明}得到
\[
     \boxed{\,p,s,t\in Y,\quad s\nmid f(t),\quad t\nmid f(s),\quad |Y|\ge5,\quad\nu\ge6.\,}
\]
这排除了 $\nu=2,4$ 的这类分配。该结论使用 Ochem 与 Rao 的指数下界，无需 abc 或 Vojta。

\textbf{追溯输入。}由\refnote{three-maximum}{最大底数的估计}，高次行向所有不小于 $p/5$ 的底数合计只给一份。接收者 $v$ 满足 $0\le \max Y-v<10^{-19}p$，且 $v\ne s$。因此 $s$ 的第二份必由 $Y$ 中另一条平方行提供。

\textbf{有限性。}在截断 Vojta 定理 A 下，若互供反例有无穷多个，则\refnote{three-return}{最短返回长度}和 $\log N/\log p$、$|Y|$、$\nu$ 都趋于无穷。每个固定的 $\nu$ 上界只容许有限多个互供反例，仍须排除这些例外。

\sect{A\quad 主指数与分叉}
令 $d_y$ 为 $Y$ 中整除 $f(y)$ 的不同底数个数。若 $\sum_{y\in Y}\max(0,d_y-1)$ 有固定上界，则\refnote{branching}{主指数 $a$ 有相应上界}，允许有向环。这一论证使用第 1 页的预印本输入。分叉数无界时还需新估计。

\sect{C\quad 十二次 Pell 分配}
在\href{SECOND/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md}{上游记号}下，\refnote{pell-quotient}{模 $C^2$ 消元}给出 $t>0.82 y^{17/39}$ 和 $C<0.004y^{29/9}$。
外部四行若各给一份，至少一枚底数的两份输入都来自 $C$ 以外。另有\refnote{pell-direct}{直接供给的同余限制}。全部分配仍未排除。

\thinrule
{\color{ash}\small 本稿供复核。18 个 Lean 文件核对 114 条局部引理，计算证书核对指定的不等式组合。几何论证和全称命题尚无完整的形式化证明。\par}
\vfill
\href{SECOND}{原题与研究资料}\hfill\href{NOTES/lean-check.txt}{Lean 核验记录}\hfill\refnote{README}{证明全文与未决问题}
\end{document}
"""


def build(folder):
    pre = PRE.replace("六次端点与十次分配", "两个分支的研究进展")
    pre = pre.replace("两个局部问题的条件性证明稿", "逐例排除与无穷子列的限制")
    tex = pre + BODY.replace("NOTES", BASE).replace("TASK", NON3).replace("SECOND", DIV3)
    (folder / "brief.tex").write_text(tex, encoding="utf-8")
    for _ in range(2):
        with (folder / "engine.txt").open("w") as log:
            run(["xelatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "brief.tex"], stdout=log, cwd=folder, check=True)
    for line in (folder / "brief.log").read_text().splitlines():
        if "Overfull" in line or "Missing character" in line:
            raise ValueError(line)
    stationery(folder / "brief.pdf", HERE / "brief.pdf", brief=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        build(Path(folder))
