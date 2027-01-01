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
记 $J=(1+Z+Z^2+Z^3+Z^4)/p$，$A=(p^2+p+1)/q$。
按题设接受整数 abc 和截断 Vojta 的预印本结论。

\textbf{六次。}\refnote{six-simple}{S1a}、\refnote{six-window}{S1b}、\refnote{six-last}{S1c} 的双极点均已排除。单极点下给 $Z,W$ 供份的行\refnote{six-degrees}{都在共同曲线上}，外部高次行的\refnote{six-orders}{指数 $a$ 有界且 $3\nmid a+1$}。S0b 中若 $W^3\mid F_5(Z)$，则\refnote{six-threefold}{双极点排除}，单极点且 $Z^2\mid G$ 时\refnote{six-local-three}{有 $Q<4R$}，故 $47/20<R<3$。

\textbf{十次上段。}全部双极点分配中，$p,q,Z$ 各自都须有\refnote{ten-circles}{绝对值不同的根}。T00 的\refnote{ten-double}{双极点}全部排除，单极点还剩 $3+1,2+2,2+1+1$。在 \refnote{t20-source}{T20 全部编号}及 \refnote{t11-source}{T11 的两条单份}中，均有 $Z\nmid A$，因此 $G=A(q+1)$ 给 $Z$ 的份额都来自 $q+1$。
在 T20 的\refnote{binary-exits}{双极点}或\refnote{j-disks}{有一份来自 $J$ 的单极点}中，若 $Q>5R$，则\refnote{binary-variable}{有 $8P-Q\ge16R$}。这里 $P,Q,R$ 分别为 $p,q,Z$ 以 $W$ 为底的对数极限。

\begin{center}\renewcommand{\arraystretch}{1.2}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}lrrrrr@{}}
\toprule 表 & 总数 & 排除单极点 & 排除双极点 & 两者均排除 & 尚缺至少一种\\
\midrule T20 & 2,000 & 1,021 & 1,375 & 926 & 1,074\\
T11 & 6,707 & 356 & 3,102 & 355 & 6,352\\
\midrule 合计 & 8,707 & 1,377 & 4,477 & \textbf{1,281} & 7,426\\
\bottomrule
\end{tabular*}\end{center}

\textbf{范围。}这 1,281 个编号包括 715 个优先项和 566 个待证项。编号记录必要条件，不能按不同整数计数。无穷子列的排除仍允许有限例外。

\sect{逐个整数的限制}
\textbf{同一条行给 $p$ 两份。}写 $1+z+\cdots+z^{n-1}=Lp^2$，$t=v_z(q+1)$。在原题 $z\nmid A$ 的条件下，$t=1$ 时\refnote{f5-triple}{行长五}与\refnote{f7-complete}{行长七}的全部分配均已逐例排除。

行长五用到\refnote{finite-descent}{单素数分母递降}。行长七用 182 个区域证明\refnote{f7-height}{分母小于 $0.8z^{5/2}$}，并证明\refnote{f7-three-inputs}{给三份的平方行必须从外部收份}。两项逐例结论都无需 abc 或 Vojta。

\textbf{两条高次行各给 $p^2$ 一份。}两条行长\refnote{high-orders}{互素，且至少一条为素数}。这也适用于 $3\mid N$。尚须排除符合这些条件的分配、同一条行的 $t=0$ 及其他剩余分支。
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

\textbf{两步来源。}若 $H^e$ 经另一平方行 $y^2$ 给 $p$ 或 $s$ 供份，则\refnote{three-peak}{$y=\max Y$}。沿无穷反例子列\refnote{three-sixth}{最终只剩 $e=4$}，此时 $H$ 至少从 $Y$ 收到\refnote{three-separated}{两份输入}。

\sect{A\quad 主指数与分叉}
采用第 1 页的预印本输入。若 $a$ 无界，在 $Y$ 内每行保留最大的一个输出，全图再保留固定 $k$ 个输出后，\refnote{branch-weight}{剩余输出的乘积}仍至少为 $p^{c_k a}$，其中 $c_k>0$。允许有向环。

若 $p\ne3$ 且 $a\to\infty$，取 $S=\{y\in Y:y\mid q+1\}$。在 $Y$ 内从 $S$ 出发，走固定正步数后回到 $S$，则\refnote{three-no-shortcut}{终点的对数}为 $o(\log q)$。主指数的统一上界尚待证明。

\sect{C\quad 混合 Pell 分支}
令 $(2+\sqrt3)^j=2w+(2T+1)\sqrt3/3$。\refnote{pell-range}{2,178 个区间的整数检验}给出 $j>10^8$。在\href{SECOND/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md}{十二次标记分配}下，进一步有 $j>10^9$、$p>10^{543\,340\,000}$，且\refnote{pell-classes}{$tJ$ 不是平方}。这些结论无需 abc 或 Vojta。

另用有效截断 Vojta 定理 A，可给出\refnote{pell-effective}{统一上界的算法}。尚未算出可枚举的上界，大指标仍未排除。

\thinrule
{\color{ash}\small 本稿供复核。42 个 Lean 文件核对 332 条局部引理，计算证书核对指定的不等式组合。几何论证和全称命题尚无完整的形式化证明。\par}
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
