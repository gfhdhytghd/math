# 奇完全数的根基上界 · 两个局部问题的候选证明

上游版本为 [`5d6a418`](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/5d6a418b321eae0690c1b947f3ef89780df9434c)。本目录只讨论[原稿](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/README.md)指定的无穷反例子列。假设包括整数 abc、截断 Vojta 和原稿引用的前置归约。未收录证明的前置引理仍作为输入。有限例外和其他分配另计。

**首次复核可以读[两页独立短证](first-read.md)。** 六次一页直接采用上游 $Q\ge2R+5$ 推出 $v\le49/45<R$。十次一页采用上游 $\gamma\le22/5$，在该页内推导外部行至多给 $W$ 两份及 $K=4$ 时的普通行限制。这两段只报告局部改进。全表的条件性排除及去掉上述两个上游输入的部分结论见下文。

| 问题 | 条件 | 本稿的结论 | 阅读入口 |
|---|---|---|---|
| [Issue 1](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/issues/1) | $e=6,\ \nu=1,\ g=0,\ h=3$ | 端点的 $13$ 行必有 $v<49/45<17/15$。另证整个分配满足 $R\le1$。 | [短稿](issue-1.md) · [只用整数 abc](e6-abc.md) · [正文](e6.md) · [全区间的 13 行](e6-13.md) |
| [Issue 2](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/issues/2) | $e=10,\ 5R>11,\ g=2,\ K_Z=\lambda=h=0$，同一条 $H^2$ 给 $Z$ 两份 | 排除[入口表](../e10-labels.csv)的 4 项 QQ 和 19 项 QE。 | [短稿](issue-2.md) · [整数界](e10-abc.md) · [QQ](e10-qq.md) · [QE](e10-reduction.md) |

**复核范围。** 这是供数学复核的工作稿。脚本只检查有限运算和标签对应。Lean 核验了[六次端点的次数差和代入](lean/Endpoint.lean)、[十次各盘的共同界](lean/Disks.lean)与 [QQ 的更强界](lean/QQ.lean)、[三行辐角的整数推断](lean/Angles.lean)和[十次两组费用的收尾](lean/Allocations.lean)。两篇全文未经独立同行评审，也没有全部形式化。以上结论不解决整个根基不等式，也不涉及奇完全数的存在性。

## 1. 六次端点和上段

记 $[X]=\lim\log X/\log W$， $P=[p],Q=[q],R=[Z]$。在单极点参数上，这些量等于以 $\deg W$ 为单位的次数。 $ib$ 表示一条平方行给 $Z$ 和 $W$ 分别供应 $i,b$ 份。 $v=6-P-R$。

**只读端点时看[正文第 1 节](e6.md)。** 在 $W\nmid A$ 且 $13$ 行双收 $q+1$ 时，令 $y=[H]$， $n$ 为 $W$ 的总极阶。单极点保留普通导数的一次损失。双极点在含实际点的实支上找到一个额外驻点。两者都给出

$$
                    3P-Q\ge 2+y+1/n .
$$

若 $R=17/15$ 且 $v\ge R$，则 $3P-Q\le61/15\le2+y$，直接矛盾。这一步只用 $Q\ge6+R$。若 $W\mid A$ 或 $H$ 收一份外部输入，[分母估计](e6-core.md)第 1 节就给 $v\le87/80$。因此 $v<R$ 的证明只需题设、根基反设和[共同曲线](curve.md)的低维截断 Vojta 输入。再用 [sixX](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 的 $Q\ge2R+5$ 得统一间距。若接受后者，单用整数 abc 也能重得 $v\le49/45$。

**若只假设整数 abc 和题设的实际分配**，[整数端点稿](e6-abc.md)不需要截断 Vojta 或 sixX，给出 $v\le1809/1600=R-13/4800$。关键是保留 $\operatorname{rad}(A)$，再利用实际外部高次行必须给出的一份。当同伴 $X^2$ 从 $V$ 收两份时，六条指定行的丰度积 $\Pi$ 满足 $Z\Pi\in\mathbb Z$。对 $CZ\Pi$ 作两次整数取余即可排除，其中 $C=f(X)/Z$。这一支的乘积等式、极限运算和余式矛盾见 [Lean 证明](lean/AbundanceLimit.lean)。

**只用 $13$ 行本身**，还可以排除它在 $4/5<R\le17/15$ 的全部情形。[单行稿](e6-13.md)不需要上游的 $Q\ge2R+5$ 或其他行型枚举。给 $H$ 一份的四次供给者满足 $15[T]\ge2+3[H]$。这是上游 [sixTJoint 第 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixtjoint) 引用的界，本稿提供了显式插值公式。双收 $q+1$ 时允许 $Q=6+R$。两种情形分别用权重 $3,1$ 取盘，再作特征二的整除比较。此证明只要求题设的实际二进圆，无需五进假设。

**排除整个 $R>1$** 用[正文第 2 至 6 节](e6.md)。三个权重 $3,1,7/3$ 分别限制总支出、排除普通行从 $V$ 收份、迫使最后一份 $J$ 出现。最后用两列的带符号赋值和辐角排除这份 $J$。局部工具为[特征二加权余式](e6-binary.md)、[纯 Z 行](e6-pure.md)、[间距、移位与三项辐角递降](e6-spacing.md)和[有限树比较](e10-disks.md)第 1、2 节。

本段沿用 [sixS](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixs)、[sixSMid](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixsmid)、[sixWLower](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixwlower) 和 [sixX](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 的入口界。端点短证不要求重跑原作者的来源枚举。要核对归约，可从 $4/5<R\le17/15$ 开始，依次读[共同曲线](curve.md)、[交叉和来源](e6-source.md)、[共根界与上段来源核对](e6-gcd.md)，以及[分母估计](e6-core.md)。它们补出 $W^3\mid q+1$、 $\lambda=0$、互供重数、特征二加强共根界，以及上段中 $Q\ge2R+5$ 的费用依据。盘内计算仍引用原稿的相应公开段落。

## 2. 十次的 23 个入口

$id$ 的形式为 `0:0:0:0:K:k:0-QQ` 或 `0:0:0:0:K:k:0-QE`。 $K$ 表示外部高次行给 $W$ 的份数。 $k$ 表示 $H^2$ 给 $W$ 的份数。 $H$ 双收 $q+1$ 时记 QQ。各从 $q+1$ 和外部收一份时记 QE。

| 来源 | $k$ | $K$ 的全部取值 | 项数 | 最后一步 |
|---|---:|---|---:|---|
| QQ | 0 | 1, 2, 3, 4 | 4 | [双收稿第 7 节](e10-qq.md) |
| QE | 0 | 0, 1, 2, 3, 4 | 5 | [归约第 2 节](e10-reduction.md) |
| QE | 1 | 0, 1, 2, 3, 4 | 5 | [归约第 3 节](e10-reduction.md) |
| QE | 2 | 0, 1, 2, 3 | 4 | 同上 |
| QE | 3 | 0, 1, 2 | 3 | [归约第 2 节](e10-reduction.md) |
| QE | 4 | 0, 1 | 2 | 同上 |

**先不使用截断 Vojta。** [整数界与必要区间](e10-abc.md)先由 $pJ=F_5(Z),\ Aq=f(p),\ Z^2\mid A(q+1)$ 给出逐个正整数的 $q^4\le41\cdot68^4 pZ^{20}$。这里 $p,Z\ge3$，不要求素性，也不需要 abc。对数极限给 $4Q\le20R+P$。结合实际份数和整数 abc，QE 须有 $3\le R\le4$，QQ 依 $K$ 取四个区间。第 5 节另用下面的二进界和重复额度，给出表内 23 项的简短收尾。

**直接限制外部供给者。** [第二个整数界](e10-supplier.md)在 $J\ge132Z$ 时给 $q^3\le242\cdot68^3p^2Z^{11}$，同样不要求素性或猜想。这两个整数界给出 $\gamma\le52/11$。对表内 23 项再用整数 abc 和实际供份，任一外部行给 $W$ 至少两份时，必是四次行，恰给两份。若它同时给 $H$ 一份且 $K=4$，至多再给一个普通底数供份。若还有 $k=1$，连同重复份数至多再给一份。这里普通底数只计给 $W$ 的普通平方行。以上限制不使用截断 Vojta。若再采用原稿的 $\gamma\le22/5$，则同样在 $K=4$ 且该行还给 $H$ 一份和 $W$ 两份时， $k=0$ 至多再给普通行一份， $k=1$ 不能再给普通行供份。

1. [入口](e10-balance.md)在 $Z$ 的二进盘上推出 $\omega>0$，由特征零的 $F_{11}$ 微分重得 QQ 的重复额度。[双收稿](e10-qq.md)给出 $Q\le5R$。第 7 节排除表中四项，第 8 节另证在同一零交叉条件下 QQ 对任何 $K,k$ 都不可能。
2. [两列辐角](e10-angles.md)把实际供给者 $T$ 作为第二列。若 $y=r-[T]<1$，大小超过 $y$ 的普通行至多两条。这一步不要求 $r<2$。当 $r<2$ 时，普通行至多给 $W$ 六份。若给满六份，只能是 $321$，且一份行大小至多为 $y$。证明不调用未附的双平方引理。
3. [二进引理](e10-binary.md)与[共同界](e10-caps.md)只需 $Z^2H\mid q+1$。逐盘比较得到 $3Q\le10R+2P-1/\deg W$。[十九项归约](e10-reduction.md)只剩 $321$。结合[移位和外部费用](e10-zero.md)第 2、3 节，得 $T$ 不再给 $W$， $k=1$ 或 $2$ 时其余供应者的费用均超限。这条路线不需要十一进分盘。
4. [备用归约](e10-backup.md)不使用上述三行新估计，保留四种列表 $321,3111,2211,3211$。当 $k>0$ 时，令 $s=[H]$。四种列表给 $3Q/4-P/2-s+3R/4>79/12$。[十一进分盘](e10-one.md)从 $Z^2W\mid f(H)$ 推出相反的弱不等式。局部计算见[分盘工具](e10-disks.md)和上游[分裂引理](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e10.md#tenuzerozsplit)。

主稿可直接用 [tenUzeroZ](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e10.md#tenuzeroz) 的双极点排除和曲线扩充。另一条读法先由[两份的来源](e10-source.md)从 $Z^2\mid A(q+1)$ 推出 $Z^2\mid q+1$，再用[共同曲线](curve.md)及[双极点排除](three.md)。[共同界](e10-caps.md)第 4 节用特征二递降证明单位盘上的严格次数界，第 5 节用实际奇整数点保留全局严格号。 $s<2R$ 便随之而来。 $\omega>0$、实际用到的重复额度与普通行余额在[入口稿](e10-balance.md)中另证。这里不再筛一次其余 116 个标签，也不要求原作者的私有程序。 $k>0$ 的另一套分段推导见[一份](e10-k1.md)、[两份](e10-k2.md)、[至少三份](e10-large.md)和[二次求导](e10-jet.md)。它们独立于上述主证明，仅供交叉核对。

## 3. 六次下段的补充研究

在 $4/5<R\le1$ 上，[小代价稿](e6-small-cost.md)和[单极点高 Q 稿](e6-single-high.md)合起来排除单极点。后一稿不把 $R>1$ 时的 $Q\ge2R+5$ 延伸到下段。另有[特征五插值](e6-five.md)、[单位范数递降](e6-five-unit.md)、[五进选盘](e6-five-disks.md)和[31 行的专门论证](e6-31.md)。

双极点时，[二进 Laurent 论证](e6-laurent.md)给 $2P<8-R$。[五进的两种情形](e6-five-two.md)另排除五进共轭交换两极的情形，以及两极间的线与 $\{|p|\le1\}\cup\{|q|\le1\}$ 无交的情形。

**加强结论。** 若采用任意固定维数、对有理点的[截断 Vojta 猜想 2.3](https://arxiv.org/pdf/math/9806171#page=6)，则可排除剩余双极点情形，进而排除整个 $e=6,\nu=1,g=0,h=3$ 分配的无穷反例子列。如原项目只假定特定低维实例，这一版本需要另列为假设。此加强不参与前两个问题的主证明。

1. [供给路径](e6-paths.md)先把高度为 $o(\log W)$ 的数列收入系数域。在最后一个独立变量上应用[相对维数一的对数 Kodaira 维数次可加定理](https://www.math.kyoto-u.ac.jp/~fujino/revisited2015-2.pdf#page=2)，再用对数微分控制各 Laurent 项的分母。这排除指数趋于无穷的输入，并将从 $q$ 出发再回到 $q$ 的有限路径放到相对双极点曲线上。
2. [全部来源与五进斜率](e6-ancestors.md)利用各列恰好收足的份数以及全部行大小之和有限，证明每个祖先都在上述路径上。比较两个半径上的范数增量，得到两端均在实际五进圆达到最大值，因而可用[双极点稿](e6-five-two.md)第 2 至 4 节。这一步允许 $5\mid N$，也允许小高度系数随子列变化。

若暂不采用上述任意维数的输入，只需在五处分裂且两极间的线触及指定集合时保留以下情形。若 $\gamma<R$，须有 $31$ 行从 $q+1,V$ 各收一份，其同伴为 $01$ 或 $02$，且 $R\le320/347$。若 $\gamma\ge R$，须有 $Q\ge4+3R$ 且 $4/5<R<1$。

## 4. 补充归约的假设

* [共同曲线](curve.md)由实际整除出发，用维数至多三的截断 Vojta 有理点猜想，把 $W,Z,p,q$ 和指定的普通行放在同一条曲线上。单极点上的论证只需这种有限维输入。这里沿用原问题的四条指定素数幂、整除分配、 $3\nmid N$、根基反设和给定的 $R$ 范围。
* [实际二进圆](two.md)通过换参数后的小盘半径和 $v_2(q+1)=1$ 证明 $q$ 的单位范数。与[三进重复供给](three.md)的 $[H]\ge b[Y]$（ $b\ge2$）合用，另证十次的双极点排除。这里用与上节相同的任意固定维数截断 Vojta 输入。只求两份短稿给出的主结果时，可按上游约定把对应归约作为输入。
* 补充篇不重建从一般奇完全数到题设分配的全过程。所用的几何和数论猜想、上游原文中的多项式论证及本文的证明均需数学复核。备用推导不参与主结论。

## 5. 复算方法

在[研究材料目录](../)用 Python 3.10 或更新版本执行。数学检查只用标准库。

~~~sh
python3 -B research/check.py
python3 -B research/check.py --export fresh.jsonl
python3 -B research/replay.py fresh.jsonl
~~~

另在[上游原稿仓库](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/5d6a418b321eae0690c1b947f3ef89780df9434c)根目录执行 `node sixSHigh.cjs` 和 `node sixX.cjs`。上游新增的两题复算结果见[复核记录](../upstream-review.md)。

导出路径须为新文件。[生成器](check.py)读取原 CSV，核对 139 个不同编号及全部 23 个未决编号，再运行各组算术检查。[线性程序](linear.py)用整数枢轴找正整数乘子。[独立复算器](replay.py)不载入搜索程序。它用有理数直接计算原式的线性组合，核对变量系数、常数项和严格性，并拒绝重复编号。

| 证明部分 | 线性证书数 | 检查文件 |
|---|---:|---|
| 六次端点、上段和 $13$ 行 | 100 | [sixth.py](sixth.py) |
| 六次端点仅用整数 abc | 40 | [abc_endpoint.py](abc_endpoint.py) |
| 六次外部费用 | 59 | [core.py](core.py) |
| 共同曲线和两题的来源 | 47 | [entry.py](entry.py) |
| 十次整数界后的五个区间和收尾 | 58 | [decic_ranges.py](decic_ranges.py) |
| 十次外部行的费用与份数 | 49 | [supplier.py](supplier.py) |
| 十次入口与 QQ 费用 | 290 | [balance.py](balance.py) |
| 十次 QQ | 7 | [check.py](check.py) |
| 十次 QE 与辐角 | 68 | [endgame.py](endgame.py) |
| 六次下段补充 | 127 | [lower.py](lower.py) |
| 十次 $k=0$ 的辅助界 | 9 | [check.py](check.py) |
| 十次 $k=1$ 的另一套分支 | 537 | [k1.py](k1.py) |
| 合计 | 1391 | [replay.py](replay.py) |

[外部行检查](supplier.py)也核对第 4.3 节的三组份数，共 48 种带符号的赋值向量。另用[二元素域](binary.py)和[五元素域](fifth.py)运算核对指定多项式恒等式。入口与 QQ 费用中含 286 个整数三元组 $(K,k,m_4)$，取遍 $K+k\le10,\ 0\le m_4\le K$。这里 $m_4$ 为四次行给 $W$ 的份数。这些是第 8 节的参数检查，和上游 23 个标签分别计数。程序不从论文自动提取不等式，也不检查解析不等式、曲线归约或分盘证明的完整性。

### 5.1 复核 Lean 证明

用 Lean 4.36.0 及 Mathlib 4.36.0，后者的提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。以下命令在材料根目录启动。变量 `MATHLIB_PROJECT` 指向已有的、已编译该版本 Mathlib 的 Lake 工程根目录。

~~~sh
src=$PWD/research/lean
cd "$MATHLIB_PROJECT"
lake env bash "$src/check.sh"
~~~

[脚本](lean/check.sh)按依赖顺序编译十九个文件，加上 `-DwarningAsError=true`。中间文件只写临时目录。共三十一条顶层定理列出公理依赖。末尾的 `#print axioms` 应仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。

* [Endpoint.lean](lean/Endpoint.lean) 中的 `endpoint_13` 从单极点情形的多项式关系推出端点比较。`endpoint_13_two_poles` 使用清去 Laurent 负幂后的整除、次数和符号条件。两者均取 `13` 行从 $q+1$ 双收。实支正性、来源分类和曲线归约由正文另证。
* [Growth.lean](lean/Growth.lean) 给出整数数列对数大小的运算规则。[AbundanceLimit.lean](lean/AbundanceLimit.lean) 的 `no_vv` 从[整数端点稿](e6-abc.md)第 4 节指定的六个大小、两个余因子大小上界、两个约数和等式及 $M=CZ\Pi$ 清去分母的等式出发，用 [Abundance.lean](lean/Abundance.lean) 的 `obstruction` 完成整数矛盾。 $M$ 必须为整数数列。这里不假设余因子有界。前三节的输入来源和 abc 应用仍由正文给出。
* [Triple.lean](lean/Triple.lean) 的 `interpolation` 验证整系数恒等式。`triple_bound` 从清去负幂的关系出发，证明单极与双极的三重零点界。分子与分母的次数、首项正性、互素条件均列在输入中。
* [Thirteen.lean](lean/Thirteen.lean) 的 `one_share` 证明单收时的平方递降。`no_13_disk` 同时处理单收和双收，允许约化重根。它假定选盘已经完成，特征二的约化域为完美域。
* [IntegerBound.lean](lean/IntegerBound.lean) 的 `pointwise` 验证[十次整数界](e10-abc.md)式 (1)，包括结式的整除和全部常数。`pointwise_cubic` 核验[第二个整数界](e10-supplier.md)式 (1)，只增加 $J\ge132Z$ 这项假设。这两条证明只用整数运算。[Allocations.lean](lean/Allocations.lean) 中的 `qe_floor` 在该稿第 3 节的供给和投影条件下证明 $\gamma\ge\min(4,2+R/2)$。不预设二进界和单极点的严格重数界。
* [Supplier.lean](lean/Supplier.lean) 中的 `caps` 从两个对数界推出[兼供稿](e10-supplier.md)式 (4)。`multiple` 在第 3、4 节的供份和两列条件下推出 $a=4,\ l=2$。`Pair` 明列两行的大小、附加行存在时的平方与奇偶障碍，以及无附加行时的核心费用。`capacity` 给 $K=4$ 的两条上界。整数 abc、向量关系、丰度积和角估计均由正文传入。
* [Entry.lean](lean/Entry.lean) 的 `Data.bounds` 从单极点实多项式关系、 $5R>11$ 和 $A$ 非常数得 $0<Q<2P,\ P\le10,\ 2P<7R,\ Q<6R$。`Supply.bounds` 从 $Z^2W^k\mid f(H)$ 推出 $s>R,\ 2s\ge 2R+k,\ s>R+k-1$。这里 $s=[H]$， $n=\deg W$。
* [Repeat.lean](lean/Repeat.lean) 的 `Supply.allowance` 核验 [QQ 的重复额度](e10-balance.md)式 (1)。`RepeatInput` 给出 $A,A'$ 的一个公因子 $d_0$，要求 $\deg A-\deg d_0\le nr+1$。这一步用到的截断 Vojta 由正文说明。
* [Binary.lean](lean/Binary.lean) 中的 `unit_disk_bound` 在任意特征二域上由局部整除与次数条件推出 $3M<10S+2m$。同文件的 `no_large_q` 排除非常数 $p,Z$ 同时满足 $p\mid F_5(Z)$ 和 $Z^2\mid f(p)$。两条定理都在任意特征二域上按正整数次数递降。
* [LargeP.lean](lean/LargeP.lean) 中的 `large_p_disk_bound` 在特征二的完美域上核验[共同界](e10-caps.md)第 3 节的 $p$ 范数大于一的情形。若取等，则必有 $M=2m=5S$。
* [Network.lean](lean/Network.lean) 中的 `max_slope` 核验有限树上的最大值原理。用到的两个函数和斜率见[分盘稿](e10-disks.md)第 2 节。
* [Disks.lean](lean/Disks.lean) 中的 `global_bound` 由有限树的最小值原理和各盘的计算证明 $3Q+1/n\le10R+2P$。`no_QE_of_disks` 把这一界传给 `no_QE`。`Family`、`Input` 和 `Local` 列出输入，包括特征零的多项式关系、斜率公式、根数总和、盘内整除和实际点的条件。构造这些盘、验证约化、根覆盖与斜率公式仍由正文完成。
* [LargeZ.lean](lean/LargeZ.lean) 的 `large_Z_QQ` 与 [Double.lean](lean/Double.lean) 的 `unit_QQ` 分别处理 $Z$ 范数大的盘和单位盘。[QQ.lean](lean/QQ.lean) 的 `QQ_bound` 使用上条数据和 QQ 的额外整除，在有限树上两次取最大值，证明 $Q\le5R$。`no_QQ_of_disks` 将这个结论传给 `no_QQ`。
* [Angles.lean](lean/Angles.lean) 中的 `no_strict_maximum_core` 核验辐角稿第 3.2、3.3 节的整数恒等式、两次整除与奇偶矛盾。同文件的 `no_equal_height_core` 核验第 4.2 节在模 $W^2$ 下的矛盾，包括 $a+b=0$ 的情形。两条定理的辐角关系、系数条件和最终严格式均由正文传入。
* [Allocations.lean](lean/Allocations.lean) 中的 `no_QE` 与 `no_QQ` 从明确列出的不等式和组合条件推出矛盾。两者均允许任意非负整数 $K,k$。下表列出两条费用定理的输入。前述两条 `_of_disks` 定理已在 Lean 中推导出部分输入。它们限于原问题的零交叉、单行双份形状。

| 定理与输入 | 对应论证 |
|---|---|
| `no_QQ`、`no_QE` 的 `hBinary` | QQ 用[双收稿](e10-qq.md)第 1 至 6 节。QE 用[共同界](e10-caps.md)式 (2)，可丢掉 $1/n$。 |
| QE 的 `hProjection` | [两列辐角](e10-angles.md)第 4 节给 $U\le6$。等号时再用[二阶移位](e10-zero.md)第 2 节得到 $y\ge2/3$。 |
| QE 的 `hTwo`、`hThree` | [外部行费用](e10-zero.md)第 3 节。 $E<1/3$ 时两份都用四次行。 $E<2/3$ 时三份中至多一份用至少六次行。 |
| QQ 的 `hDiff`、`hRep`、`hBalance` | [入口稿](e10-balance.md)式 (1)(2)。`no_QQ_of_disks` 已用 `Supply.allowance` 推出前两项。 |
| QQ 的 `hRows`、`hHigh`、`hFourth`、`hOther` | [双收稿](e10-qq.md)第 7.2、7.3 节的普通行与供给者费用。 |
| QQ 的 `hMany`、`hSix` | [双收稿](e10-qq.md)第 7.3、8.2 节中 $U\ge7$ 与 $U=6$ 时的投影、移位和五次本原根比较。 |

## 6. 排版与阅读

[排版程序](typeset.py)将两份短稿、主证明、六次下段和两题的补充归约编为一册。每篇的节号和公式号独立。可以点击目录、正文中的交叉引用和页脚。青色链接在本册内跳转，蓝色链接指向上游及外部文献。按 $k$ 分段的另一套备用推导只收在 Markdown 源文件中。

排版需要 XeLaTeX、TeX Gyre、newpxmath、Noto Serif CJK SC、Noto Sans CJK SC 以及 Python 的 reportlab 和 pymupdf。复算数学证书无需安装这些排版工具。

~~~sh
python3 -B research/typeset.py --output output/pdf/odd-perfect-e6-e10.pdf
python3 -B research/typeset.py --brief --output output/pdf/odd-perfect-brief.pdf
~~~
