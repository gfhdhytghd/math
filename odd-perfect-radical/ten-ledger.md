# 十次两张清单的精确不等式核对

记号随[原始表格说明](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/cases/README.md)。两个表分别取 $(g,K_Z)=(2,0),(1,1)$。本篇给[核对程序](inventory.py)所用的不等式和推导。所有结论均在[共同入口](common-curve.md)的无穷子列上。表中的“待证”标签与“优先”标签使用完全相同的检验。

## 1. 实际来源和三个余项

写 $V=F_{11}(W)/p,\ \beta=10-P$， $s=v_Z(A)$， $c=v_W(A)$，故 $0\le s\le g,\ 0\le c\le h$。先用 [T20 来源定理](t20-source.md)和 [T11 来源定理](t11-source.md) 排除不可能的 $s$。因此只在 T11 单行双份且 $U\le5$ 时保留 $s=1$，其余均只须检查 $s=0$。各项均保留表中指定的 $c$。两条行时写 $x=[H]\ge y=[L]$，单行时写 $y=0$。另记

$$
 \gamma=2r+E,\quad B_{\rm ext}=4r+E,\quad X_A=\omega-sR-c,\quad
 C_{\rm two}=2x+2y-2R-k-i .
$$

$B_{\rm ext}$ 计外部高次列的全部输入，亦等于这些行的总输出大小。 $C_{\rm two}$ 计指定平方行除去 $Z,W$ 后的余项。令 $d_Q,d_V,d_J,d_E$ 等于指定行从四种来源收取的大小，按字母出现次数乘以该行大小后求和。于是

$$
\begin{aligned}
 &X_A\ge0,\quad Q\ge (g-s)R+h-c+d_Q,\quad
   \beta\ge d_V,\quad 4R-P\ge\lambda+d_J,\\
 &B_{\rm ext}\ge K+K_ZR+d_E,\qquad
   B_{\rm ext}\ge X_A+C_{\rm two}+L_U .
\end{aligned}                                                   \tag{1}
$$

这里 $L_U$ 是其余普通行给完 $U$ 份 $W$ 后的余项总大小下界，见第 2 节。上述两个关于 $B_{\rm ext}$ 的下界分别用于外部输出和外部输入，不能把右端相加。通用条件 $5R>11,\ 2R+8+\gamma\le Q=2P-\omega,\ P\le10,\ P+\lambda\le4R$ 来自[十次入口](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/OPEN_CASES.md)。

对每条指定平方行，若大小为 $z$、给 $Z,W$ 的份数为 $b',j$，则

$$
 2z\ge b'R+j,\qquad
 (b'-1)R+(j-1)_+\le z\le R+{\bf1}_{j>0}+r .                    \tag{2}
$$

这是输出大小与整数 abc 的根基估计。由[大列定理](large-columns.md)，单极点时行坐标是同曲线的多项式，左侧第二个比较严格，因 $`Z^{b'-1} W^{(j-1)_+}`$ 整除其导数。若有共根，直接将乘积整除在该根处的总阶减一即可。双极点时由[三进限制](three-fibres.md)还可把该下界提高为 $`b'{\bf1}_{b'\ge2}R+j{\bf1}_{j\ge2}`$，单行已由[双极点稿](ten-double.md)完全排除。

两条行的 $x\ge R$ 来自模 $Z$ 间距，单行由 $2x\ge 2R+k$ 得到。两条行还有 $y\le r+{\bf1}_{i+k>0}$，其余限制见[两列投影第 4 节](ten-projection.md)。T20 用[二进次数界](ten-cap.md)和[整数余式](../odd-perfect-e6-e10/research/e10-abc.md)的 $2Q\le8R+P,\ 4Q\le20R+P$，且 $s>0$ 时 $Q\le 2R+P$。

## 2. 其余普通行

把只给 $W$ 而不给 $Z$ 的平方行依实际份数 $j\ge1$ 分组，大小为 $z$。有 $z\ge j/2,\ z\ge j-1,\ z\le1+r$。同一 $j$ 组至多一条大小小于 $j$，因 $W^j$ 整除两底数之差或两底数之和加一。双极点时 $j\ge2$ 还有 $z\ge j$，故可取 $L_U=\max(0,U-1)$。

单极点使用[混合份数的四个整数同余](mixed-shares.md)和一、二份行的移位。对 $U\le10$ 的整数分拆取最小余项 $\sum(2z-j)$ 的下界，依次为

$$
\begin{array}{c|rrrrrrrrrrr}
 U&0&1&2&3&4&5&6&7&8&9&10\\
 L_U&0&0&0&1&4/3&9/5&23/10&3&10/3&19/5&43/10 .
\end{array}
$$

至多一条这样的行大小超过 $r$，见[单列投影](../odd-perfect-e6-e10/research/e10-angles.md)第 2 节。故 $r<2/3$ 时 $U\le2$， $r<1$ 时 $U\le3$，见[混合份数第 3 节](mixed-shares.md)。两条指定行的分配还有更强结论， $U>0$ 时 $r\ge1/2$， $U\ge2$ 时 $r\ge1$。若 $U\ge7$ 且 $r<2$，对任一外部行 $T^a$ 必有 $r-[T]\ge1$，否则对 $W,T$ 的两列投影给 $U\le6$。当 $[T]=0$ 时上面 $r\ge1$ 也足够。若 $T^a$ 给大小 $z$ 的目标一份，则 $2[T]+E\ge z/2$，从而 $\gamma\ge 2+z/2$。当 $r\ge2$ 时换成 $\gamma\ge4$ 即可。于是 $U\ge7$ 时 $K>0$ 蕴含 $\gamma\ge5/2$， $K_Z>0$ 蕴含 $\gamma\ge3$。

## 3. 实际付款人的代价

使用[前置手册第 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/PREREQUISITES.md)作为输入，特别是同列两份需 $5z/4$，以及 $\gamma\ge7/10$。若一条外部行给大小 $z\ge R$ 的目标一份，则 $\gamma\ge z/2+7/20$。四次行由手册的加入后估计，因为 $z>2$。六次或更高的行直接给 $\gamma\ge2z/3$。此式分别用于 $Z$ 和 $H$，不把两个下界相加。

若给 $W$ 的 $K$ 份中有 $m$ 份由四次行给出，这些行合计费用至少 $m-1/2$，见[四次行计数](../odd-perfect-e6-e10/research/e10-qq.md)第 7.3 节。余下每份至少占用 $2/3$ 的 $\gamma$ 和 $1/3$ 的 $E$，故

$$
              \gamma\ge 2K/3-1/6,\qquad \gamma+E\ge K-1/2 .
$$

第一式在 $m=0$ 时直接用 $2K/3$。这里只按 $W$ 的实际份数计，允许兼供。

## 4. 两个高次行的公共输入

写撇号为单极点上的普通导数，双极点时用 $t\,d/dt$。所有大小按 $\deg W$ 归一，双极点按两极的总阶归一。保留 $(\mathrm{VJ})$ 型行的两倍大小，以及 $(\mathrm{VV}),(\mathrm{JJ})$ 型行的一倍大小，和记为 $D_{JV}$。有

$$
            2P+\lambda+D_{JV}< 6R+1,                         \tag{3}
$$

两种极点都取严格号。事实上令

$$
 D_0=11W'JZ(Z-1)-5Z'VW(W-1).
$$

两项的次数上界分别为 $6R+1-P,\ R+12-P$，单极点再减 $1/\deg W$。第一项在无穷处严格主导，因 $5R>11$。在共同根处作比较用

$$
 pD_0=11W'Z(Z^5-1)-5Z'W(W^{11}-1).
$$

若 $F_5(Z),F_{11}(W)$ 的零阶为 $u,v$ 且均正，则右侧阶至少 $u+v-1$，若 $u=v$ 则首项抵消，至少 $u+v$。后者也可把右侧写为 $ZW(Z^5-1)(W^{11}-1)$ 乘以两个对数导数之差。单边零点仍至少有 $u+v-1$ 阶。以上给出 $p$ 和 $D_{JV}$ 在 $pD_0$ 处所需的全部阶。具体说，给定共同指定的阶 $d$ 和单边指定的双份总阶 $2e$，则 $u+v\ge2d+2e$，要保留的阶是 $2d+e$。若 $W$ 为零点，则 $v=0$， $W'$ 的损失由 $W^\lambda\mid J$ 和另一项的 $W$ 因子处理，更直接地， $u>0$ 时 $W'$ 项阶至少 $u$，另一项也至少 $u$。故 $W^\lambda$ 亦保留。双极点下，[正半轴变号](six-simple.md)还给出至少一个额外的正实零点，因为 $5R>11$，而指定行和主列均在正半轴无根。这证明 (3)。

## 5. 同时计算 $G,V$ 的重数

下面将[重根余额](../odd-perfect-e6-e10/research/e10-balance.md)扩充到两张表。把 $G V$ 中的 $Z^g W^h$ 除掉，余项记为 $D$。用实际整数计算

$$
            C=\lim\frac{\log(D/\operatorname{rad}D)}{\log W}.
$$

则

$$
               C\le a_*:=24-Q+\omega-(g-1)R-h .                \tag{4}
$$

单极点时严格。这里允许 $D$ 有未加入曲线的素因子。

用第 4 节的导数，置 $B=A+1$，

$$
\begin{aligned}
 C_0&=W(W-1)V,\quad E_0=11W',\\
 D_1&=(10W-11)W'V-W(W-1)V',\\
 L&=2E_0-D_1,\qquad M=E_0-2D_1B+C_0B',\\
 \mathcal D&=M^2-LM+BL^2 .
\end{aligned}
$$

有 $C_0p'=D_1p+E_0$ 及 $C_0G'-2D_1G=Lp+M$，故

$$
     \mathcal D=(Lp+M)(M-Lp-L)+L^2G .
$$

$\mathcal D$ 非零，归一化次数为 $4+2\beta+2\omega$，单极点再减 $2/\deg W$。确实在极点， $D_1$ 首项为 $C_0$ 的首项乘 $p$ 的首项的对数导数， $M$ 首项同理由 $C_0B$ 乘对应的 $-Q$ 次数系数给出。若 $\omega>0$ 则 $M^2$ 主导。若 $A$ 为常数，则 $B\ge2$，最高阶三项的合计为 $4B^2$ 乘以 $D_1$ 的首项平方。双极点取两个端点作相同计算。

令 $D_{\rm sf}$ 为 $D$ 的不同零点各取一次所得的无重部分。逐点有

$$
            Z^{g-1} W^h D/D_{\rm sf}\mid \mathcal D .            \tag{5}
$$

事实上 $V$ 非零处至少保留 $G$ 的零阶减一，在 $W$ 的零点处还保留 $G$ 的全部零阶，因为 $C_0$ 在那里为零。若 $V$ 的零阶为 $a\ge1$， $W$ 在该点取十一次本原根， $W'$ 的阶至少 $a-1$。于是 $D_1,L,M$ 至少有 $a-1$ 阶， $C_0$ 至少有 $a$ 阶，故 $\mathcal D$ 至少有 $2(a-1)+\operatorname{ord} G$ 阶，足够保留 $GV$ 的总阶减一。这里 $Z,W$ 不共根。若有公共零点，在有理曲线上取该点的有理共轭轨道所给的多项式因子，清掉固定坏素数后，对实际参数取值必是二者的公共因子。更直接地， $Z,W$ 都是实际取素数值的坐标，曲线上的每个这样的坐标只有一个有理闭零点且阶为一，见下段。

说明这一素数值事实。以有理参数写坐标，零除子和极除子分别用互素齐次整式表示。实际参数取互素的两个整数坐标，两个齐次整式的值的公因子被固定结式控制。因函数值为整数，分母值有界。取子列使归一化实参数收敛，极限必为分母的零点，所以不可能同时是任何分子因子的零点。每个正次数分子因子的绝对值都趋于无穷。若分子可分成两个正次数有理因子，清分母后其乘积不可能是固定有界因子乘一个素数。故分子不可约且无重根。两个坐标若共根，则该不可约因子相同，在充分大的实际点其任一大素因子同时整除两个不同素数，矛盾。

按[截断计数](../odd-perfect-e6-e10/research/e10-balance.md)第 3 节，在曲线上将所有极点与 $D_{\rm sf}$ 的零点作约化边界，有

$$
 \frac{\deg D_{\rm sf}}{\deg W}
             \le \lim\frac{\log\operatorname{rad}D}{\log W}+\eta .
$$

$\eta=0$ 用于两个极点， $\eta=1/\deg W$ 用于单极点。确实只在固定坏素数外计数，参数碰到极点被 $W$ 的整性排除，在 $D$ 的零点处则产生相应的素因子。 $D$ 的极点全在所列极点中，每个极点的阶由商的恒等式确定。由 (5) 的次数界扣掉最多 $\eta$ 即得 (4)。

## 6. 从重复份到外部列

对 $Z,W,p,q$ 之外的底数 $z$，令 $m_z=v_z(GV)$。记 $D_{\rm high}$ 为外部高次列从 $G,V,J$ 和外部高次行收取的总大小。记 $r_m$ 为其中 $m_z>0$ 的列的底数大小之和。再令 $T$ 为除 $p$ 外全部平方底数的总大小， $U_0$ 为其中 $m_z=0$ 的总大小。所有这些量都先对实际乘积取相对对数，再沿子列取极限，不在无穷和中逐项取极限。因 $p,q$ 已收满， $GV$ 不能再给它们供份。逐列计数得

$$
\begin{aligned}
  2T+D_{\rm high}&=2R+10-\lambda-h-K+4r+E ,\\
 C&=P+10-gR-h-T+U_0-r_m .
\end{aligned}
$$

第一式用 $g+K_Z=2$，第二式从 $\log D$ 扣去所有收到至少一份的底数的根基。代入 (4) 得

$$
 \mathcal B_*:=D_{\rm high}+r-2r_m+2U_0
       \le 38-6P+4\omega+4R-h-\lambda-K+5r+E .                  \tag{6}
$$

单极点严格。这个推导可核对[前置手册](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/PREREQUISITES.md)中的乘积修正定义。

令 $D_{QV}$ 为指定行中两份均在 Q、V 内的大小之和， $D_{\rm out}$ 为两份均在 J、E 内的大小之和。由实际重复份和 $A/(Z^s W^c)$ 的根基至多为 $r$，有

$$
  C\ge D_{QV}+\max(0,X_A-r).
$$

而 $D_{\rm high}\ge r_m$， $r\ge r_m$， $D_{\rm high}\ge X_A$，还有 $D_{\rm high}\le B_{\rm ext}-C_{\rm two}-L_U$，故

$$
 \mathcal B_*\ge2D_{\rm out}+
         \max(0,X_A-r,r-B_{\rm ext}+C_{\rm two}+L_U) .
$$

这两式只统计实际份数，不要求不同的收款列没有共同的付款人。

## 7. $W$ 附近的整数余式

若 $c=1$，有 $W\mid f(V)$，因 $pV\equiv1\bmod W$。故 $2\beta\ge1$。若还满足 $h\ge2$，将[关于 Z 的整数余式](../odd-perfect-e6-e10/research/e10-source.md)第 1 节替换为 $W,V$，只需 $pV\equiv 1+W\bmod W^2$，给 $\beta+\omega\ge2$。

对 $1\le h\le6$，令 $M=(1-W)V$。由 $pM=1-W^{11}$ 及 $W^h\mid G$，有正整数

$$
             D=\frac{1+M+B M^2}{W^h},\quad B=1+A,\qquad
                     d=[D]=22-Q-h .
$$

在实际项上 $D\equiv1\bmod W-1$。另由模 $(W-1)^2$ 的等式， $D\equiv1-(W-1)(h+V)\bmod (W-1)^2$。若 $D=1$，则 $V\mid W^h-1$，但 $V\mid F_{11}(W)$ 且 $(11,h)=1$，故 $V\mid11$。此时 $W-1\mid h+V$ 无法成立。因此

$$
        C_1=\frac{D-1}{W-1}>0,\qquad
        C_2=\frac{C_1+h+V}{W-1}>0
$$

皆为整数，第二项由同一个模 $(W-1)^2$ 的计算得到。有 $[C_1]=d-1$， $[C_2]=\max(d-2,\beta-1)$。设 $\xi$ 为十一次本原单位根，则

$$
         a_1(\xi)=\frac{\xi^{-h}-1}{\xi-1},\qquad
         a_2(\xi)=\frac{a_1(\xi)+h}{\xi-1}.
$$

两者都是代数整数，由 $W$ 模 $V$ 的关系得到 $V/\gcd(V,11)\mid \operatorname{Norm}(C_j-a_j(\xi))$，可将 $\xi^{-h}$ 写为 $\xi^{11-h}$，在 $\mathbb Z[\xi]$ 中运算并映入 $\mathbb Z/V\mathbb Z$。分母 $\xi-1$ 在模 $V$ 下的可逆性仅可能被 11 妨碍。严格地说， $11$ 在 $F_{11}(W)$ 中至多一次，故去掉 $V$ 中的 11 后作此整除就够了。两个 $a_j$ 均非有理数，第一项等于 $F_{11-h}(\xi)$，第二项可先把分子中的常数 11 用 $\sum_{i=0}^{10}(1-\xi^i)$ 代替再除。非有理性也见下段。因此范数非零，给出

$$
           10(d-1)\ge\beta,\qquad
                \max(10d-20,10\beta-10)\ge\beta .               \tag{7}
$$

核对第二项的非有理性。若 $a_2(\xi)=b\in\mathbb Q$，则

$$
       \xi^{11-h}-1+h(\xi-1)-b(\xi-1)^2=0 .
$$

当 $h\ge2$ 时左侧是次数介于五与九之间的非零有理多项式在 $\xi$ 处的值。当 $h=1$ 时次数为十，却没有三次项，不能等于 $F_{11}$ 的倍数。第一项用同一理由或直接比较 $F_{11-h}$ 的次数。表中 $h=0$ 时不套用 (7)。

## 8. 来源和极点类型的附加分支

对 T20 的单极点检查[单极点分盘第 1 至 4 节](t20-disks.md)。由该文和[J 供份的分盘](j-disks.md)，有 QQ 或至少一份来自 J 时直接用 $3Q<10R+2P$，否则保留该严格上界和 $3Q\ge16R$ 两个分支。对 T20 双极点按[单项式的例外](t20-laurent.md)分为 $3Q\le10R+2P$，以及 $P>3R$ 且 $2Q=8R+P$。

两条单份时，对每条从 J 收份的行，令 $s_0$ 为其大小， $s_1$ 为另一条的大小。用[整数余式](j-share.md)给出的 $2Q\le15R-4s_0$ 及二择一 $Q\le7R-2s_0$ 或 $s_1\ge P+s_0-3R$。两个方向有条件时分别计算。各项分支与第 7 节及允许的 $s$ 取笛卡儿积。每个分支的证书都独立检查，分支不要求互斥。

在 T20 中，另将 $Q\le5R$ 与 $Q>5R$ 分开。以下只对后一支附加条件。

* 双极点时用[二进消去](binary-exits.md)、[第三份的排除](third-copy.md)、[含非常数 B 的求导](binary-variable.md)和[双收导数界](qq-derivative.md)，得到 $8P-Q\ge16R$ 及 $2R+2\lfloor h/2\rfloor+2y{\bf1}_{L\text{ 双收}}\le P$。若 $H$ 双收，必有 $x>R+k$，否则还可计入 $2x$，而 $2R+2x\ge4R>P$。
* 单极点只在至少有一份来自 J 时用[J 供份的分盘](j-disks.md)。有 $8P-Q\ge16R$，且 $L$ 双收时有 $2R+2y<P$。若 $hP>10\omega$，或第 4 节所列实际盘的充分条件成立，还用前一项的严格版，包括对 $H$ 双收的限制。程序用 $c>0$，或 $i>0$ 且 $L$ 从 J 收份或双收，或 $k\ge2$ 且 $H$ 双收，或 $h\ge2,\ k>0$ 且 $H$ 的输入是 QQ 或 QJ。若这些条件都不满足，则保留 $hP\le10\omega$ 这一分支。若 $h=k=0$，不需要 $W$ 的条件。

## 9. 新增的不等式

* 若输入含 J，用[互供整数商](reciprocal.md)给出的大小区间。若输入含 V 且该行也给 $W$ 供份，取同一引理的十次区间。两项检验按每条实际行分别进行。
* 给 $W$ 的 $K$ 份，以及 $Z,H,L$ 各列从外部收到的指定份额，用[外部合计第 4、5 节](combined-cost.md)的 (3)、(4)。在 $U\ge7$ 时另用该文第 2 节的二择一。两条指定行都从 J 收份时另加第 3 节的两行乘积限制。
* 双极点时每条行大小还受[单份之和](simple-shares.md)限制。若它给 $W$ 至少两份，则按 $\lambda$ 是否为零决定能否把 $Z$ 计入补足的单份。再按[外部合计末式](combined-cost.md)扣去所有实际给 $W$ 供份的外部行。在核对程序中只需对两条行的较大份数使用这一步。
