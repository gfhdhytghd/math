# 六次无反向供份时的四组插值

取 S0a 或 S0b 的[共同曲线](common-curve.md)，即 $e=6,\ \nu=0$。 $Z,W$ 各给 $p$ 一份， $F_5(Z)$ 还给 $W$ 恰好 $\lambda$ 份。记 $Z,W,p$ 的归一化次数为 $R,1,P$。下文对单极点和双极点均成立，不需要局部约化假设。

$$
       \boxed{7P\le4\max(2R+8-\lambda,\ 5R+1-\lambda).}          \tag{1}
$$

单极点时取严格号。取 $\lambda=3,\ R=7/3$，给出 $P\le116/21$，而 $P\le6$ 和 $2P+\lambda<6R+1$ 只给出 $P<6$。第 3 节给出整段上的费用界。

## 1. 给公共根附上一个比值

以点号表示单极点的普通导数或双极点的 $u\,d/du$。写

$$
       A_0=\frac{5\dot Z W(W^7-1)}{p W^\lambda},
       \qquad B_0=\frac{7\dot W F_5(Z)}{p W^\lambda}.
$$

两者都是多项式或 Laurent 多项式。事实上 $p\mid W^7-1$， $F_5(Z)$ 中有 $W^\lambda$，当 $\lambda\ge1$ 时 $W^{\lambda-1}\mid\dot Z$，因为 $F_5$ 在特征零下可分。 $W$ 与 $p$ 互素，两个分母所需的重数能同时保留。于是

$$
 [A_0]\le R+8-P-\lambda,\qquad
 [B_0]\le4R+1-P-\lambda.                                      \tag{2}
$$

此处方括号表示对极阶的上界，双极点按居中的指数区间计，单极点两式右边各再减 $1/\deg W$。

令 $s(z)=z(z-1)$。按[公共零点的重数计算](six-simple.md)，

$$
                     p\mid A_0-s(Z) B_0.                       \tag{3}
$$

确实原来的导数式被 $p^2$ 整除，除去 $pW^\lambda$ 后在 $p$ 的根处保留指定阶。没有在模 $p$ 意义下除以 $B_0$，它在某些根处可以为零。

## 2. 每次留下三个值

对每个五次本原单位根 $\delta$，取两个一次多项式

$$
 v_\delta(z)=z+2+\delta,\qquad
 u_\delta(z)=-(3+2\delta+\delta^2)z+\delta^4 .
$$

它们满足恒等式

$$
       s(z)v_\delta(z)-u_\delta(z)
            =\frac{F_5(z)}{z-\delta}.
$$

设 $H_\delta=v_\delta(Z)A_0-u_\delta(Z)B_0$。在 $p$ 的任意零点， $Z$ 取四个五次本原单位根之一，记为 $\xi$。当 $\delta\ne\xi$ 时，右边在该点的零阶等于 $F_5(Z)$ 的零阶，至少是 $p$ 的零阶。由 (3) 得

$$
                             p^3\mid\prod_\delta H_\delta .     \tag{4}
$$

这个计数允许各组大小不同。

各 $H_\delta$ 非零。取单极点或分裂后的一个极点，坐标和导数都可选实系数。 $v_\delta(Z)A_0$ 与 $u_\delta(Z)B_0$ 的最高次系数分别是非零实数和非实数，因为 $Z$ 在该处有真极点，且

$$
          \operatorname{Im}(3+2\delta+\delta^2)
                      =2(1+\operatorname{Re}\delta)\operatorname{Im}\delta
                      \ne0.
$$

因此即使两个次数相同也不会抵消。由 (2)、(4) 得

$$
          3P\le4\big(R+\max(R+8,4R+1)-P-\lambda\big),
$$

单极点右边再减 $4/\deg W$。即为 (1)。

## 3. 整段上的限制

使用 $2R+4+\gamma+\omega\le2P$ 和 $P\le6$。若 $\lambda=3$，由 $W^2\mid\dot Z$ 有 $R\ge2$。于是

$$
 \gamma+\omega\le
 \min\left(8-2R,\ \max\left(\frac{2R+12}7,\frac{26R-44}7\right)\right)
                  \le\min(3,6R/5).                            \tag{5}
$$

在 $2\le R\le7/3$，第一条斜线已给两个界。在 $7/3\le R\le5/2$ 用第二条斜线， $R\ge5/2$ 用 $8-2R$。因此 $\lambda=3$ 时 $K_Z\le1$。这里使用[同列两份的题设下界](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/PREREQUISITES.md#3-actual-payers--实际供给者) $\gamma\ge5R/4$。特别地， $m_Z=4-g-K_Z\ge1$。

对 $\lambda=2$，同样有

$$
 \gamma+\omega\le
 \min\left(8-2R,\ \max\left(\frac{2R+20}7,\frac{26R-36}7\right)\right)\le7/2 .
$$

$R\le9/4$ 时两条斜线都不超过 $7/2$，其余用 $8-2R$。对于两种 $\lambda$，这些都只是在共同曲线上的大小上界。
