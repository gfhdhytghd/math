# 十次入口 · $A$ 非常数与 QQ 的重根余额

先对 QQ 和 QE 一起证明 $\omega>0$，然后证明[双收稿第 7 节](e10-qq.md)在零交叉时用到的两个余额。第一个由 $F_{11}$ 的微分恒等式得到，比直接代入[上游入口](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e10.md#tenuzeroz)的重复额度多保留至少 $1/\deg W$。第二个只需统计哪些输出落在外部高次列。证明不使用原项目未附的计数程序。关于 $g=2$ 如何给出 $Z^2\mid q+1$，见[来源核对](e10-source.md)。关于双极点的独立论证，见[三进重复供给第 3 节](three.md)。

## 1. 为什么 $A$ 非常数

本节只假定两种来源共有的下列整除与大小条件。单极点曲线有有理参数 $z$，唯一极点取为无穷。各坐标是在实际有理点取所给整数值的有理系数多项式。令 $n=\deg W>0$，以 $n$ 为单位计次数。有

$$
 \begin{gathered}
    pV=F_{11}(W),\qquad f(p)=Aq,\qquad
    G=p^2+p+B=A(q+1),\qquad B=A+1,\\
   p\mid F_5(Z),\qquad Z^2H\mid q+1,\quad Z^2\mid f(H),\\
    \beta=[V]=10-P,\quad
    \omega=[A]=2P-Q\ge0,\quad R=[Z],\quad s=[H].
 \end{gathered}
$$

还用 $Q\ge2R+8+\gamma$ 以及 QQ 的 $Z^2H^2\mid q+1$ 或 QE 的 $\gamma\ge s/2$。后者因为提供 $H$ 一份的外部高次行至少要付该份大小的一半。由 $Z^2\mid f(H)$ 得 $Z\mid H'$，故 $s>R$。

反设 $\omega=0$，则 $A$ 为常数，在实际点为正奇整数，故 $0<|B|_2<1$。在 $\mathbb C_2$ 上只取 $\{|Z|\le1\}$ 的极大闭盘。它们覆盖 $Z$ 的所有根，也覆盖 $p$ 的所有根，因为 $p\mid F_5(Z)$。取其中一个有 $p$ 根的盘。 $Z$ 的范数为一，归一化约化后记 $p,Z$ 的次数为 $m,S$，即盘内根数，均为正。

约化后仍有 $p\mid F_5(Z)$，所以 $(p,Z)=1$。设约化前 $p$ 在该盘的范数为 $u$。

* 若 $u>1$， $G$ 的归一化约化是 $p^2$ 的常数倍。若 $|B|_2<u<1$，则是 $p$ 的常数倍。若 $u<|B|_2$，则是非零常数。这些都不可能被 $Z^2$ 整除。
* 若 $u=1$，直接约化给 $Z^2\mid p(p+1)$。若 $u=|B|_2$，先把 $p,G$ 都除以 $B$ 再约化，得 $Z^2\mid p+1$。两种情形都得到最后这个整除。这里 $p$ 的约化非常数，所以没有整体抵消。

在特征二下写 $pJ=F_5(Z)$，则 $Z^2\mid1+Z+J$。右端非零，因为 $Z+1$ 与 $F_5(Z)$ 互素。因此 $\deg J\ge2S$，即 $m\le2S$。各盘求和有 $P\le2R$。

于是 $Q=2P\le4R$。QQ 给 $Q\ge2R+2s>4R$，矛盾。QE 给 $Q\ge2R+8+s/2>5R/2+8$，故 $R>16/3$，又有 $Q>20$，与 $P\le10$ 冲突。两种来源都已证明 $\omega>0$。

## 2. 对 QQ 求导，消去 $p$

以下取 QQ， $g=2,\ K_Z=\lambda=h=0$，允许 $k\ge0$。由 $Z^2\mid q+1$ 和 $g=2$ 可知 $Z\nmid A$，由 $h=0$ 可知 $W\nmid A$。 $p,q$ 的份数均收满，而 $3\nmid N$ 保证平方行之间不能供份。故在实际整数上， $A$ 的素因子均为外部高次底数。它们的根基大小至多为 $r$。

撇号均表示对单极点参数 $z$ 求导。记

$$
 \begin{aligned}
   C&=W(W-1)V,\qquad E_0=11W',\\
   D&=(10W-11)W'V-W(W-1)V',\\
   L&=2E_0-D,\qquad M=E_0-2DB+CB'.
 \end{aligned}
$$

由 $(W-1)pV=W^{11}-1$ 求导得到

$$
              Cp'=Dp+E_0,\qquad
              CG'-2DG=Lp+M .
$$

因此 $G$ 的每个 $j$ 重根使 $Lp+M$ 至少消失 $j-1$ 阶。用 $p^2+p+B=G$ 消去 $p$ 后，

$$
       \mathcal D=M^2-LM+B L^2=(Lp+M)(M-Lp-L)+L^2G
$$

在该根处也至少消失 $j-1$ 阶。

这里 $\mathcal D$ 不会恒零。设 $c=\deg C=(2+\beta)n$。 $D$ 的首项是 $C$ 的首项乘以 $Pn/z$，因为 $10n-\deg V=Pn$。于是 $L$ 的次数为 $c-1$，而 $M$ 的首项是 $CB$ 的首项乘以 $-Qn/z$，因为 $\omega-2P=-Q$。由 $\omega>0$， $M^2$ 严格主导，故

$$
              \deg\mathcal D=(4+2\beta+2\omega)n-2 .
$$

令 $A_{\mathrm{sf}}$ 是 $A$ 的无重根部分， $d=\deg A_{\mathrm{sf}}$。有

$$
                      ZH\, A/A_{\mathrm{sf}}\mid\mathcal D .
$$

逐点核对即可。若 $A,Z,H$ 的零阶分别为 $a,i,j$，则 $G$ 的零阶至少 $a+2i+2j$。只要其中至少一个为正，减一后仍不少于 $\max(a-1,0)+i+j$。这允许各因子共根。也可令 $d_0$ 是 $A$ 与 $A'$ 的任一公因子。对 $G=A(q+1)$ 用乘积法则， $d_0ZH$ 同时整除 $G,G'$，故整除 $\mathcal D$。取 $d_0=A/A_{\mathrm{sf}}$ 即可。

## 3. $A$ 的根基与严格余量

在 $\mathbb P^1$ 上取约化除子 $`\Delta=\{\infty\}+\operatorname{div}_0(A_{\mathrm{sf}})`$。使用[截断 Vojta 猜想 2.3](https://arxiv.org/pdf/math/9806171#page=6)的有理点情形。若 $z$ 是实际参数点， $h(z)$ 是绝对对数高度，则对每个 $\epsilon>0$，

$$
          (d-1)h(z)\le N^{(1)}(\Delta,z)+\epsilon h(z)+O(1).
$$

因 $W(z)$ 是整数，除固定有限个素数外 $z$ 是整的。确实在系数均整且首项系数为单位的素数处，参数若非整， $W$ 的最高次项便严格占优。固定坏素数可放入例外集。其余素数处，碰到 $\Delta$ 只可能因该素数整除 $A(z)$。故右端计数至多为 $\log\operatorname{rad}(A(z))+O(1)$。又 $n h(z)=\log W(z)+O(1)$，从而

$$
                            d/n\le r+1/n .
$$

令 $\ell_0=4+2\beta+2\omega-R-s=24-Q+\omega-R-s$。由第 2 节先不计 $A$ 的重根，再保留它们，分别得

$$
                 \ell_0\ge 2/n,\qquad
                 \ell_0\ge\omega-r+1/n .                       \tag{1}
$$

这里用截断猜想的维数只有一。若直接采用上游重复额度的两个弱不等式，双收稿同样成立。

[Lean 核验](lean/Repeat.lean)把 $\deg A-\deg d_0\le nr+1$ 作为截断 Vojta 给出的输入。它从 $d_0\mid A,\ d_0\mid A'$ 和各多项式关系推出 (1) 的两个严格余量。核验 $M$ 的次数时，改写为

$$
           pM=E_0(p+2B)-C(2Bp'-pB').
$$

括号内的导数与[六次端点](e6.md)同形，因 $\deg B<2\deg p$，其次数恰为 $\deg B+\deg p-1$。

## 4. 普通行总大小

给 $W$ 的普通平方行记为 $X_i^2$，各给 $j_i$ 份， $U=\sum j_i=10-K-k$， $D_1=\sum [X_i]$。在实际整数上

$$
                A\cdot\frac{f(H)}{Z^2W^k}\cdot
                 \prod_i\frac{f(X_i)}{W^{j_i}}
$$

整除全部外部高次素数幂的乘积。因为列 $p,q,Z,W$ 在扣除所写的指定份数和本分配的其他指定份数后均不能再收，这些因子又全来自平方行。合计大小至多为 $4r+E$，故

$$
                 2D_1\le U+4r+E-\omega-(2s-2R-k).               \tag{2}
$$

这个论证保留共同素因子的全部重数，并不要求不同平方行的余项互素。
