# 六次交叉供给　双极点最后的三条普通行

本篇完成 S1c 双极点的排除，合并后有

$$
  \boxed{\text{S1a、S1b、S1c 均不存在双极点的无穷反例子列。}}
$$

沿用[共同曲线](common-curve.md)和[全部来源](../odd-perfect-e6-e10/research/e6-ancestors.md)的假设，包括整数 abc 和每个所需固定维数的截断 Vojta 定理 A。这个结论允许三在实二次域内分歧。它不涉及单极点、六次的 $\nu=0$ 或有界范围内的逐例问题。

## 1. 为什么必有一条混合行从欧拉行收两份

[S1a 及单份限制](six-simple.md)、[S1b 及费用区间](six-window.md)和[四条行排除](six-relations.md)依次给出剩余情形

$$
 \begin{gathered}
    e=6,\ \nu=1,\ \lambda=g=0,\quad W^2\mid q+1,\quad
    K=K_Z=1,\quad m_W=3,\ m_Z=2,\\
    5/6<R<1,\quad 1\le\gamma<4/3,\quad 1/2\le r<2/3,\\
    P\ge R+5/2>3R,\quad
    2P\le8-R,\qquad 0<\omega,\quad 2j+\omega<R,\qquad j=4R-P .
 \end{gathered}                                                 \tag{1}
$$

其中 $W^2\mid q+1$ 还用到题设 S1 的 $\gcd(A,ZW)=1$。三份 $W$ 来自不同普通行。四条行已排除，故恰有三条普通行，其中 $H,L$ 各给 $W,Z$ 一份， $X$ 仅给 $W$。 $X$ 是大小不超过 $r$ 的小行，因混合行大小至少 $(1+R)/2>r$。由模 $W$ 的两根间距， $[H],[L]\ge1$。

两条混合行的输入只能来自 $q+1,J,V$ 及外部高次行，其中

$$
           pJ=F_5(Z),\quad pZV=F_7(W).
$$

$J$ 大小 $j<1/2$，不能支付。外部高次行总输出至多 $2\gamma$，其中至少 $1+R$ 已给 $W,Z$，余下

$$
                      2\gamma-1-R<5/6<1 .                      \tag{2}
$$

故也不能支付。又 $[V]=6-P-R\le7/2-2R<2$，它对两行合计至多给一份。于是有一条混合行，记为 $H$，满足 $H^2\mid q+1$。下文写 $u=[H]\ge1$。证明不要求 $u<1+R$。

## 2. 为递降保留一组外部行

令 $\mathcal D$ 为实际给 $W$ 或 $Z$ 供份的外部高次行的集合，兼付者只取一次。这个集合至多两条，且各指数均固定。选取其中也收到 $H$ 供份的那些，组成 $\mathcal D_H$，写 $b_D=v_D(f(H))$。定义

$$
           M=WZ\prod_{D\in\mathcal D_H}D^{b_D}.
$$

记 $a_D$ 为 $D$ 的实际指数，它是固定偶数。由 $H$ 的全部输出守恒，其余接收者只能是 $\mathcal D$ 外的外部高次行。它们的整列总大小至多为 $2\gamma-1-R$。确实，全部外部高次列的总大小至多 $2\gamma$，单是 $\mathcal D$ 中的输出就至少有 $1+R$。即使 $\mathcal D$ 中有的行未从 $H$ 收份，它的整列也可从其余接收者的费用中删除。由 (2) 得

$$
                   [M]\ge2u-(2\gamma-1-R)>u .                  \tag{3}
$$

这是保留这些行的原因。单独的 $WZ$ 不一定大于 $H$。

由[主列范数稿](main-units.md)和[四条行稿第 1 节](six-relations.md)， $W,Z,p,q,A,J,H$ 在同一实际二进圆上范数均为一。 $H$ 不是欧拉行，所以 $H$ 的所有输出因子也具范数一，特别是 $\mathcal D_H$ 中的各行。将所需有限组坐标和商放在同一层，直接约化并省略横线。得到支集两端居中的 Laurent 多项式，满足

$$
 \begin{gathered}
    pJ=F_5(Z),\qquad pZ\mid F_7(W),\qquad
    W^2H^2\mid G=p^2+p+B,\qquad B=A+1,\\
    M\mid f(H),\qquad
    Y_D\mid F_{a_D+1}(D)\quad(D\in\mathcal D_H),
 \end{gathered}                                                  \tag{4}
$$

其中 $Y_D$ 为 $D$ 实际支付的 $W$ 或 $Z$ 中任意一个。 $B$ 的支集长度为 $\omega$。所有长度都按 $W$ 的跨度归一。式 (3) 仍成立，因为所选因子的两端都保留。

## 3. 全组可以同时开平方

在特征二令 $\partial=T\,d/dT$。由 (4) 有

$$
                  W^2H^2\mid\partial G=\partial p+\partial B .
$$

导数支集在长度 $P$ 的中心区间内，但 $2+2u\ge4>P$，所以 $\partial p=\partial B$。于是

$$
           p\partial J=(Z+1)^2\partial Z+J\partial B .
$$

右端支集上界 $\max(3R,j+\omega)<P$，故 $\partial J=0$。又 $J$ 与 $Z+1$ 互素， $(Z+1)^2\mid\partial B$，而 $\omega<2R$，故 $\partial B=\partial Z=\partial p=0$。

因此 $p$ 是平方。因 $p\mid F_7(W)$ 且 $F_7$ 在特征二下可分， $p$ 的 $2m$ 重根处 $\partial W$ 至少消失 $2m-1\ge m$ 阶。于是 $\sqrt p\mid\partial W$，但 $P/2>1$，故 $\partial W=0$。

对于任何 $D\in\mathcal D_H$， $Y_D$ 现已是平方。由 (4) 求导， $`Y_D\mid F'_{a_D+1}(D)\partial D`$。因 $a_D+1$ 为奇数， $`F_{a_D+1}`$ 可分，故 $Y_D\mid\partial D$。但 $[D]\le r<\min(1,R)$，所以 $\partial D=0$。这一步把实际给主列供份的各条外部行一起带入递降。

最后 $M$ 为平方。由 $M\mid f(H)$ 求导得 $M\mid\partial H$，用 (3) 即有 $\partial H=0$。这里即使某一 $D$ 在 $M$ 中反复出现，仍保留全部 $b_D$ 份。

至此 (4) 的各个量都可同时开平方。关系式的系数在二元域中，开方后整除和等式不变，所有支集长度同时减半。以新的 $W$ 归一后， (1) 中用到的数值条件、 (3) 和各行的大小比较仍成立。可以无限重复，违反 $W$ 具有正整数跨度。最后的三条行因此不可能。
