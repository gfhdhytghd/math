# 奇完全数的根基上界 · 两个分支的研究进展

[两页汇报 PDF](brief.pdf) · [逐项覆盖表](coverage.csv) · [核对程序](inventory.py) · [Lean 核验记录](lean-check.txt)

设 $N$ 为奇完全数， $\sigma(N)=2N$。目标是证明其不同素因子的乘积 $\operatorname{rad}(N)$ 严格小于 $\sqrt N$。**全称命题仍未解决。** 本稿把能排除单个整数的论证、排除无穷反例子列的论证、有效上界和仍待处理的候选分开列出。

* **$3\nmid N$。** [F7a 已逐例排除](f7-pair.md)，无需原题的余因子乘积界。同一条高次行给 $p$ 两份、欧拉行给 $z$ 一份时，[行长五](f5-triple.md)和[行长七](f7-complete.md)的分配均已逐例排除。这两种行长尚须处理 $t=0$。六次和十次的主坐标可放到同一条曲线上。六次 S1a、S1b、S1c、S0b 中 $\lambda=3$ 的分配及十次上段 T00 的双极点情形均已排除。这里允许三在分裂两极的实二次域内分歧。T20 全表和 T11 的两条单份分配都要求 $Z\nmid A$。T01 的三条单份和单条三份中，给 $Z$ 供份的外部行只能为四次或六次。上游两张表共 8,707 个编号，现有 1,281 个编号在两种极点下均排除。这里的编号指无穷子列的必要条件，同一分配可能出现在不同编号下。
* **$3\mid N$。** 若 $p^2$ 从两条平方行各收一份，且与其中一条互供，则至少需要五个模三余一的平方底数，因此 $v_3(N)\ge6$。这项整数结论不依赖 abc 和 Vojta。混合 Pell 分支的[逐段检验](pell-range.md)给出 $j>10^8$，十二次标记分配进一步有 $j>10^9$。按题设采用截断 Vojta 定理 A 时，每个固定的 $v_3(N)$ 上界只容许有限多个互供反例。对经新平方行回到互供对的两步高次来源，无穷子列上[最终只剩四次](three-sixth.md)。

## 原题和工作假设

[Issue 3](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/issues/3) 采用 [未决分组](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/OPEN_CASES.md)、[前置条件](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/PREREQUISITES.md) 和 [逐例任务](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md) 的固定版本。另一分支采用 [被三整除时的共同题设](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/START.md) 和 [A、B、C 三个方向](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/tree/5ab07c39652d8378c3469bd34e1c276634ed10bb)。

使用反设 $\operatorname{rad}(N)^2\ge N$。欧拉素数 $q$ 的指数只能为一， $p$ 是唯一给 $q$ 供份的底数， $a=v_p(N)$。写 $F_j(z)=1+z+\cdots+z^{j-1}$， $f=F_3$。一条行 $X^{a_X}$ 给 $Y$ 的份数是 $v_Y(F_{a_X+1}(X))$。表中分配按实际来源计重，每列合计恰为 $a_Y$。

本文是供复核的候选证明。注明使用时，按题设接受 [整数 abc 预印本](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L119-L138) 和 [截断 Vojta 定理 A 预印本](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L289) 为输入。后者逐次用于固定模型。涉及旧题时沿用[上一轮的两项结论与引理](../odd-perfect-e6-e10/)。本文没有独立验证这些外部输入。

## 一　三不整除 N 时的无穷子列

取精确素数幂 $Z^4,W^e,p^2,q$， $e=6$ 或 $10$。写 $[X]=\lim\log X/\log W$， $P=[p], Q=[q], R=[Z]$， $r$ 为其余高次底数的根基大小。下列“排除”均指在所列条件下不存在无穷反例子列。

| 分支 | 已有结论 | 仍需处理 |
| --- | --- | --- |
| S1a | [双极点全部排除](six-simple.md)。普通行至多三份，外部行至多两份，不够六份 | 单极点 |
| S1b | [双极点全部排除](six-window.md)。实际两份外部输入的费用超过 $4/3$ | 单极点 |
| S1c | 双极点先排除两份外部输入，再用[四条行的角关系](six-relations.md)及[三条行的二进递降](six-last.md)排除一份外部输入 | 单极点 |
| S0b | [四组插值](six-interpolation.md)适用于两种极点。双极点有[单份限制](six-cross.md)，排除 $g=K_Z=0$，且[三份全部排除](six-threefold.md)。三不分歧时两份只余 $g=K_Z=2$。[单极点的三进界](six-local-three.md)给出 $g=2$ 且给三份时 $Q<4R$ | 单极点及双极点余下的一份、两份 |
| S0a | [共同曲线](common-curve.md)同时包括 $W,Z,p,q$ 及至少有一份已知曲线输入的普通行 | 各组曲线上的实际分配 |
| 十次全部 | [大列定理](large-columns.md)将所有给 $Z$ 的普通行和外部高次行加入共同曲线 | [十一进次数界](eleven-clusters.md)在不分歧且约化良好时加强部分区间。其他局部情形及各分配仍待排除 |
| T01、T11 | [外部行乘法阶](third-order.md)必须等于指数加一且不被三整除，排除指数无界和 $8,14,20,\ldots$。T01 的三条单份及单条三份中[进一步只剩四次、六次](t01-index.md) | 其余外部指数与分配 |
| T00 | [三进局部计算](three-fibres.md)、[重复份排除](ten-double.md)及[投影](ten-projection.md)合用，双极点全部排除。单极点排除 $4$ 和 $1+1+1+1$ | 单极点的 $3+1,2+2,2+1+1$ |
| T10、T01 | 双极点排除 $3,2+1$，三条单份有[额外限制](ten-projection.md) | T10 这两种极端拆分中[还有来源限制](t11-source.md)。双极点三条单份与单极点仍待排除 |
| T20 | [二进次数界](ten-cap.md)给全表 $2Q\le8R+P$，因而 $r\le R-3/2$。[两份均来自 q + 1](t20-source.md)。另有[单极点的例外盘](t20-disks.md)和[双极点的等号](t20-laurent.md) | 见下表 |
| T11 | [单行两份的双极点](ten-double.md)覆盖全部 420 个相关编号。另有[两条单份时的来源定理](t11-source.md) | 见下表 |

**S0b 的三份。** 写 $W^\lambda\mid F_5(Z)$。把 $p$ 的根依 $Z$ 在这些点取到的五次本原单位根分为四组，每次保留三组再相乘。取 $\lambda=3$ 时，两种极点均有 $\gamma+\omega\le\min(3,6R/5)$，所以 $K_Z\le1$。双极点下还可在特征三先除去两坐标的共同三次幂。三倍重数求导不损失一阶，故 $R\ge3$，与入口冲突。单极点且 $g=2$ 时，[三进分盘](six-local-three.md)给出 $47/20<R<3$ 及 $r<R-2$。若另有外部行给 $Z$ 供份，则该行只能是四次，且 $R>29/10$。

**六次交叉供给的单极点。** 对 S1a、S1b、S1c，[次数与根基界](six-degrees.md)将所有给 $Z,W$ 供份的普通平方行放到共同曲线上。若外部高次行 $T^a$ 给其中一列 $Y$ 供份，它也在同一条曲线上，[指数有界](six-orders.md)且 $\operatorname{ord}_Y T=a+1$， $3\nmid a+1$。因此 $8,14,20,\ldots$ 均排除。余下乘法阶和分配仍需处理。

**六次交叉供给的双极点。** 从[主列二进范数](main-units.md)出发，得到 $2P\le\max(4R+1,8-R)$。两份外部输入与此界冲突。仅一份时，给两列付款的普通平方行有三条或四条。四条时，把两个角组合约成最简整数比，按范数大小和二进约化的最低阶排除。三条时，把给主列的外部行一同纳入开平方步骤，得到[最后的矛盾](six-last.md)。三不分歧时还可另用[三进重数](six-cubic.md)、[四条行的辐角](six-four.md)和[两份递降](six-second.md)交叉核对。

**二进约化。** 两种极点下，[常数情形的分盘](constant-disks.md)给出 $g\ge2$ 时必有 $\omega>0$。在所有六次和十次双极点分配中，[按每个点的全部原像计数](binary-exits.md)证明，欧拉行与范数大于一的行合起来，必须给无穷多条单位范数的行供份。将这些行的总大小与二进赋值合用，[主列范数稿](main-units.md)证明 $p,q,W,Z,A$ 均为单位范数。对 T20，当 $Q>5R$ 时，可进一步排除[多出第三份的约化](third-copy.md)，并用[两个商的导数恒等式](binary-variable.md)与[双收导数界](qq-derivative.md)限制 $P$。若有一份来自 $J$，[单极点分盘](j-disks.md)也给出相应的限制。

**校正说明。** [T01 第 1、2 节](t01-index.md)修正了公共零点估计中的次数，增加 $g=0$ 时的重复份计数。T01 对外部指数的结论保留。T11 的两条单份中，外部指数 $a\ge12$ 时两行都比 $r$ 大。 $a=10$ 的同一推论仍待证明。这项推论未用于下表。

**单份与重复份。** [三进根的配对](simple-shares.md)要求重复份必须有同样大的一组单份，且给重复列供份的底数不能算入。这同时给出 T11 单行双份的短证。

**十次上段的圆周限制。** 在全部 T 组的双极点情形， $p,q,Z$ 中的每一条行都必须有绝对值不同的根。[代数单位引理](torus-integral.md)处理了随序列变化的系数。若接收者的根都在同一个以零为圆心的圆周上，给一份的平方行至少和它一样大。这直接处理 T20、T10、T01 中的 $Z$。T11 的两条单份还要用[旋转与反射引理](torus-rotation.md)及[两个二次式的消元](ten-circles.md)。这个判别条件没有记录在原表编号内，因此不改变下表的计数。

**双极点路径。** 从[小分母表示](double-path.md)出发，用[奇阶旋转引理](odd-rotation.md)证明[两条中间行也可固定](balanced-roots.md)。这适用于有向路径的两个端点已经固定的情形。另有[后续两层的总量下界](first-layer.md)。[环面轨道引理](torus-orbit.md)给出每一层上全部根的共轭性。由此证明[小于接收者的平方来源](torus-descent.md)不需要更高次的幂覆盖。对[四次、六次来源](torus-shares.md)，若其大小严格小于接收者的一半，也有同一结论。一般路径和无界幂覆盖尚待处理。

### 两张清单

[不等式及其证明](ten-ledger.md) · [同列混合份数](mixed-shares.md) · [互供的大小比](reciprocal.md) · [外部行兼供多列](combined-cost.md) · [从 J 收份的整数余式](j-share.md) · [每项状态](coverage.csv) · [整数线性组合证书](certificates.json) · [原表说明](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/cases/README.md)

| 表 | 总数 | 排除单极点 | 排除双极点 | 两者均排除 | 尚缺至少一种 |
| --- | ---: | ---: | ---: | ---: | ---: |
| T20 | 2,000 | 1,021 | 1,375 | 926 | 1,074 |
| T11 | 6,707 | 356 | 3,102 | 355 | 6,352 |
| 合计 | 8,707 | 1,377 | 4,477 | **1,281** | **7,426** |

两者均排除的编号中，715 个属原表优先项，566 个属原表待证项。两种极点分别计数时可以重叠。`linear` 表示在该极点下每个来源分支都有整数线性组合证书，`proof` 指双极点单行两份的文字证明，`open` 仅表示本次未排除。两个表以外的结论不计进这 1,281 项。

## 二　三不整除 N 时的逐例问题

**F5 的新下界。** 在 $F_5(z)=Lp^2,\ f(p)=Aq,\ z\mid q+1$ 的题设下，[六个整数多项式](f5-height.md)给出 $(A+1)L>z^{31/40}$。当外部高次行给 $z$ 合计两份，即 $t=1,\ j=2$ 时，[所有来源均已逐例排除](f5-two-shares.md)，包括同一条四次行、四次和六次各给一份的情况。

[2,371 个输入项](f5-polynomials.csv) · [复核程序](check_f5.py) · [复核记录](f5-check.txt) · [局部恒等式](lean/F5Height.lean)

**F5 中欧拉行给一份的全部去向。** 以下均为逐个整数的结果。 $j$ 是外部高次行给 $z$ 的份数， $x^2$ 指单份行， $y^2$ 指给两份或三份的行。表中 $D$ 是最初的核心丰度积的最简分母。以下六项均已逐例排除。行长五仍需处理欧拉行不给份的情形。

| $j$ | 平方行给 $z$ 的拆分 | 结论 |
| --- | --- | --- |
| 2 | $1$ | [所有来源排除](f5-two-shares.md) |
| 1 | $1+1$ | [所有来源排除](f5-singles.md)，包括一条行从外部收两份 |
| 1 | $2$ | [所有来源排除](f5-double-end.md)，含两条四次行分别补给两列 |
| 0 | $1+1+1$ | [所有来源排除](f5-no-external-z.md) |
| 0 | $2+1$ | [所有来源排除](f5-pair.md)，含两条不同四次行 |
| 0 | $3$ | [所有来源排除](f5-triple.md)，含 $y$ 从欧拉行和一条四次行各收一份 |

**余下高次行较大时。** 记 $M$ 为除 $z$ 外的高次行乘积 $\prod T^{a_T-2}$。若 $2M>1.001\cdot 5^{46}z$，[二十一个多项式](f5-weight.md)给出 $AL>z^{171/200}$。另有 $L\ge z^{14/25}$ 时， $AL>z^{179/200}$。这一条件对表中 $j=1$ 的单行双份成立。单行三份的证明无需这一条件。

**单行三份。** 由[实际供给者](f5-last-sources.md)与[下一层来源](f5-next.md)，只需考虑 $f(y)=Jz^3$、 $F_5(R)=cy$ 的四次来源。[一个六的倍数](f5-triple.md)给出 $JL>35z$。再以 9 个整数多项式覆盖 135 个区域，把加入来源后的分母限制为一个素数 $x$。[沿供给者递降](finite-descent.md)给出剩余高次行的乘积平方至少为 $x^{4/3}/100$，与上界冲突。

[11,533 个输入项](f5-triple-polynomials.csv) · [区域表](f5-triple-cells.csv) · [复核](check_f5_triple.py) · [局部恒等式](lean/F5Triple.lean)

**单行双份。** [下一层来源](f5-next.md)把 $U=y/z$ 限制到 $U<z^{0.084}$。[两个整数的证明](f5-double-end.md)先给出 $U^6 L^{3/2}>z/210$，再确定最简分母。最后一个整数模三余一而绝对值小于一，矛盾。[局部恒等式和余数](lean/F5DoubleEnd.lean)

**混合分配。** [实际供给者的限制](f5-last-sources.md)和[十六个区域的整数多项式](f5-mixed.md)先把 $D=xy$ 归约到两条四次行。[加入下一条来源](f5-next.md)后，分母和其余外部行的大小要求落在两个区域内。[最后的整数检验](f5-pair.md)同时排除两个区域。相同的分母估计还排除单行三份时的六次来源。

[较强下界的系数](f5-weight-polynomials.csv) · [覆盖表](f5-weight-cells.csv) · [复核](check_f5_weight.py) · [混合分配的系数](f5-pair-polynomials.csv) · [复核](check_f5_pair.py) · [局部引理](lean/F5Pair.lean)

[Lean 核对](lean/F5Inputs.lean)涵盖模素数的余式、二次式、奇偶性和第二个整数的消元。

**F7 中欧拉行给一份的全部去向。** [分配表和逐例证明](f7-complete.md)覆盖 $j=0,1,2$。用 23 个多项式和 182 个区域得到[严格上界](f7-height.md) $D<0.8z^{5/2}$，另用一个四的倍数证明[给三份的平方行必须从外部收份](f7-three-inputs.md)。这两项合用，再核对同列底数间距、输入来源和扩充后的分母，即可排除 $t=1$ 的全部分配。下文保留早先的局部证明。

[32,363 个输入项](f7-height-polynomials.csv) · [区域表](f7-height-cells.csv) · [复核程序](check_f7_height.py) · [输出](f7-height-check.txt) · [局部恒等式](lean/F7Inputs.lean)

**F7a 已逐例排除。** [统一证明](f7-pair.md)允许给 $z$ 两份的外部来源取任意高次指数，也允许同一行给两份。若 $t=1,j=2$，两条平方行给 $z$ 的份数分别为一和二，且它们都从 $q+1$ 收满输入，则出现矛盾。证明不用原题的 $BJ<z^{45/31}$，也不用 abc、Vojta 或十次编号表。

[较强结论的 23 区证书](f7-pair-polynomials.csv) · [复核程序](check_f7_pair.py) · [输出记录](f7-pair-check.txt) · [原版 14 区证明](f7a.md)

**F7b 中两份外部输入的原证明。** 外部给两份时，[仅一条平方行](f7-one-row.md)的三份或四份均不可能。若欧拉行也给一份，[所有拆分](f7-pair.md)只剩 $f(u)=Bz,\ f(v)=Jz^2$，其中 $u$ 从外部再收一份。此时[外部必为两条不同的四次行](f7-external.md)，满足 $F_5(R)=bz^2,\ F_5(S)=cu$。底数 $R,S$ 中恰有一个整除 $B$，且只整除一次。[两列证明](f7-two-columns.md)将 $R,S$ 及给它们供份的平方行都加入丰度积，只余分母 $S$、一份或两份平方底数，逐一给出整数矛盾。至此 $t=1,\ j=2$ 全部排除。其中的剩余分母 $z^2u$ 也被新的[分母上界](f7-height.md)直接排除。

[来源分析的局部恒等式](lean/F7Residual.lean) · [两列证明的局部恒等式和间距](lean/F7TwoColumns.lean)

* [实际分母和常数](finite-core.md)给 $N<2q^6$，并计算 F5、F7 的外部份数。[小分母排除](finite-single.md)给出四类逐例排除，含 $D=z$。
* 原版 F7a 证明的两个前置界为[移位计算](two-share-shift.md)的 $J<10^{1/4}z^{26/31}$，以及 $u+v+1\equiv0\bmod z$ 时[两个余式的消元](f7-opposite.md)给出的 $BJ<4.01z^{5/4}$。
* [同源两份的有效界](effective-repeat.md)给出全部偶指数的显式塔式上界。数值远超可枚举范围，F5、F7b 在 $t=0$ 时的界内整数仍待排除。
* **两条不同高次行给 $p$ 各一份。** [行长定理](high-orders.md)给出两条行长互素且至少一个为素数。若其中一条为合数，记为 $n$。除 $n=9$ 外，另一条行长 $m$ 小于 $n$，并有依赖 $n$ 的显式上界。例如行长 35 不可能出现。这些逐例结论也适用于 $3\mid N$。
* [F2 的两条不同高次行](effective-pair.md)给出计算指数上界和有限曲线清单的方法。这里没有运行例外集算法，也没有在每条曲线上得到 $N$ 的上界。E 的其余部分、F2 的逐例排除及 G 的全局合并仍未完成。

## 三　三整除 N 时的三个方向

**A · 主指数。** 令 $Y$ 为模三余一的平方底数集合。对 $y\in Y$，令 $d_y$ 为 $Y$ 内整除 $f(y)$ 的不同底数个数。若 $\sum_{y\in Y}\max(0,d_y-1)$ 有固定上界，则主指数 $a$ 有相应上界，允许有向环。特别地，任意固定的 $v_3(N)$ 上界都给出主指数上界。还可按每条边所给底数的相对对数计权。[按大小计算的分叉定理](branch-weight.md)证明，若 $a$ 无界，则每行保留最大的一个输出、全图再保留任意固定 $k$ 个额外输出后，剩余输出的乘积仍至少为 $p^{c_k a}$，其中 $c_k>0$。尚无对所有分叉数一致的上界。

在 $p\ne3,\ a\to\infty$ 时，令 $S$ 为 $Y$ 中整除 $q+1$ 的底数。对任意固定正步数，从 $S$ 出发且回到 $S$ 的[游走终点](three-no-shortcut.md)都满足 $\log y=o(\log q)$。还可把同一条平方行给 $p$ 和 $S$ 的份额[合并估计](three-edge-cost.md)。若 $\log\max Y$ 至少为 $\log q$ 的固定正比例，则 $\log N/\log q\to\infty$。

[两端根基小的路径](sparse-path.md) · [有环时的主指数](three-large.md) · [相邻行估计](adjacent.md) · [单后继](one-successor.md) · [有界分叉定理](branching.md)

**两份高次输入。** 当 $p^2$ 的两份输入来自两条不同高次行时，[行长互素](high-orders.md)仍成立。若一条行长被三整除，则它只能是三的幂。达到 27 或更大时，另一条行长必须为五。

**B · 两份平方输入。** [互供子族](three-mutual.md)证明若 $s,t$ 是不同平方底数， $p\mid f(s), f(t)$ 且 $s\mid f(p)$，则 $t\in Y$、 $s,t$ 互不给份、 $|Y|\ge5$。[从最大平方底数回溯](three-maximum.md)可知，高次行向不小于 $p/5$ 的目标总共只给一份，且 $s$ 的另一份必来自 $Y$。在截断 Vojta 定理 A 下，若互供反例有无穷多个，则[最短返回长度](three-return.md)、 $\log N/\log p$、 $|Y|$ 与 $v_3(N)$ 都趋于无穷。保留有限例外，指数无界的互供、不互供以及单行双份分配仍需处理。

[二进圆上的传递](three-annulus.md)排除了全路径都代数依赖于互供对时的高次来源。再处理独立坐标，得到[两步路径定理](three-two-steps.md)。若高次行 $H^e$ 给一条新的平方行 $y^2$ 供份，且 $y$ 给 $p$ 或 $s$ 供份，则[微分形式与两个极点](three-sixth.md)进一步排除六次。在这样的无穷反例子列上最终只有 $e=4$，且 $1/3<\lim\log_p H\le1/2$，这里先取极限存在的子列。对于固定的 $C$，满足 $y\le Cp$ 的此类互供反例只有有限多个。

在同一条两步路径上， $y$ 必为 $Y$ 中的[最大底数](three-peak.md)，这一步对逐个整数成立。沿无穷反例子列， $y$ 最终不能直接给 $H$ 回供。欧拉行或与原互供对不交的另一对互供平方行都不能[在有界步数内走到原互供对](three-separated.md)。因此 $y$ 的另一份输入来自 $Y$，并且 $H$ 的四份输入中至少三份来自平方行，其中至少两份来自 $Y$。部分运算见 [Lean 文件](lean/ThreePeak.lean)。

**C · 混合 Pell 分支。** 令 $(2+\sqrt3)^j=2w+(2T+1)\sqrt3/3$。[区间证书](pell-range.md)用三行整数的行列式一次排除整段指标。全部混合 Pell 候选都须满足 $j>10^8$ 和 $p>10^{44\,279\,000}$。若还满足十二次标记分配的全部条件，则 $j>10^9$ 和 $p>10^{543\,340\,000}$。这份检查从小指标重新算起。对任意两个不同的标记指标 $j_1<j_2$，还有 $7j_2>8j_1$，包括计算范围以外的指标。另用有效截断 Vojta 定理 A，可以给出整个混合 Pell 分支[统一上界的算法](pell-effective.md)。尚未算出可枚举的数值上界。

**十二次标记分配。** [两个平方和直接供给](pell-direct.md)排除平方数 $C$，并给出 $s,w$ 直接给份时的同余条件。[三个独立的平方类](pell-classes.md)进一步排除 $tJ$ 为平方的情形。当 $s$ 给足四份，固定 $y,v,A,t,J$ 后 $C$ 至多有一个候选。[二阶整除式](pell-quotient.md)进一步给出 $t>0.82 y^{17/39}$ 和 $C<0.004 y^{29/9}$。因此外部四份由四条不同的平方行各给一份时，至少一枚底数的两份输入均来自 $C$ 以外。若给最大底数 $T$ 补一份的平方底数 $\ell$ 直接从 $s$ 或 $w$ 收份，两条[最短路径](pell-return.md)都要求 $\ell<0.0031T/y^{115/72}$，其中从 $w$ 收份时还有 $\ell>0.62T^{4/7}$。全部分配仍未排除。

## 复核方法

在本目录运行 `python3 -B check_f5.py`，可从 2,371 个输入项复算行长五的 6 个区间。运行 `python3 -B check_f7_pair.py`，可从 5,396 个输入项复算扩大后的 23 个区域。原版 F7a 另运行 `python3 -B check_f7a.py`，复算 5,193 个输入项和 14 个区域。另运行 `python3 -B check_f5_mixed.py`，复算混合分配的 443 个输入项和 16 个区域。运行 `python3 -B check_f5_weight.py`，复算加强下界的 52,815 个输入项和 177 个区域。运行 `python3 -B check_f5_pair.py`，复算两条四次行的 1,420 个输入项和 22 个区域。运行 `python3 -B check_f5_triple.py`，复算单行三份的 11,533 个输入项和 135 个区域。运行 `python3 -B check_f7_height.py`，复算行长七分母上界的 32,363 个输入项和 182 个区域。以上八项均只用标准库。

Pell 的[2,178 段记录](pell-range.csv)用 [C++ 整数程序](pell_range.cpp)与 [Python 重放程序](pell_range.py)复算。完整命令及内存提示见[计算与复核](pell-range.md)。分别用 GCC 和 Clang 编译并独立重算，所得 CSV 逐字节一致。仅运行 `python3 -B pell_range.py --receipt pell-range.csv` 可查区间覆盖和误差界，不重算大整数证书。

在本目录用 Python 3.9 或更高版本运行。十次清单检查只用标准库和本仓库已有的[精确线性组合核对器](../odd-perfect-e6-e10/research/linear.py)。第一条命令下载两张指定版本原表，先核对 SHA-256，再按原始不等式检查每条证书，最后比对整份覆盖表。可选 `--cases /path/to/cases` 读取本地原表。第二组命令从头搜索并逐字节复核。

~~~sh
python3 -B inventory.py
target="$(mktemp -d)"
python3 -B inventory.py --rebuild "$target"
cmp coverage.csv "$target/coverage.csv"
cmp certificates.json "$target/certificates.json"
~~~

[42 个 Lean 文件](lean/)共核对 332 条引理。使用 Lean 4.36.0 与 [Mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。在已构建相应 Mathlib 的环境中运行 `lake env python3 /path/to/odd-perfect-radical/check_lean.py`。程序逐文件编译，警告按错误处理，并检查公理列表。[复核记录](lean-check.txt)只列出 `propext`、`Classical.choice` 与 `Quot.sound` 的子集。范围是部分恒等式、余式、次数或不等式的推导。几何论证、整数分配的穷尽性以及全称命题均未完整形式化。
