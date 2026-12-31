# 双极点 · 二进实际圆上保留 $p$ 的递降

本篇只在特征二的 Laurent 多项式环内证明局部结论。用它可处理 $2P=8-R$ 的等号，限制两份同源的普通行，并使[下段稿](e6-small-cost.md)无需预设双极点的严格次数亏损。

## 1. 输入及记法

设 $k$ 为代数闭特征二域，所有多项式均在 $k[T,T^{-1}]$ 内。记 $\partial=T\,d/dT$。对非零多项式 $L$，取其最小、最大指数所成的闭区间，记长度为 $|L|$。下文的指数和长度统一除以 $W$ 两端的原始跨度，因而 $|W|=1$。 $|L|$ 正是按同一单位计数的非零根总重数。乘积的区间等于两区间之和。称区间 $[-a/2,a/2]$ 为大小 $a$ 的中心区间。若用它作上界，只要求支集包含于该区间，允许零多项式。

采用 [sixX 第 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 的实际二进圆和完整的两端。 $p,Z,W$ 的区间分别等于大小 $P,R,1$ 的中心区间， $B$ 的支集在大小 $\omega$ 的中心区间内。设

$$
 \begin{gathered}
    4/5<R\le1,\qquad 2P\ge Q\ge4+2R+27R/40,\qquad
    \omega=2P-Q,\\
    pJ=F_5(Z),\qquad pZV=F_7(W),\qquad
    W^3\mid G=p^2+p+B .
 \end{gathered}                                                   \tag{1}
$$

无关常数倍可吸收到 $J,V$ 中。 $J,V$ 的两端分别为大小 $j=4R-P,\ v=6-P-R$ 的中心区间。除整除外，下文不对 $B$ 的根或两端另作假设。

## 2. $W,Z$ 为平方时， $p,B$ 也必须为平方

证明中只用

$$
 P>3,\quad P\le4R\le4,\quad
             j+\omega=4R+P-Q\le 6R-4-27R/40\le53/40 .
$$

若 $\partial W=\partial Z=0$，则

$$
  J\partial p=p\partial J,\qquad W^3\mid\partial p+\partial B,\qquad
                     W^3\mid p\partial J+J\partial B .
$$

若 $\partial J=0$，马上有 $\partial p=0$，又 $\omega<3$ 给 $\partial B=0$。

反设 $\partial J\ne0$。置 $L=J\partial B/\partial J$。消去 $p$ 得

$$
              W^3\mid(\partial J)^2(L^2+L+B).
$$

右边是支集在大小 $2j+2\omega<3$ 的中心区间内的 Laurent 多项式，故恒零。首一方程给 $L\in k[T,T^{-1}]$，且 $L$ 的支集在大小 $\omega/2$ 的中心区间内。若 $L=0$，则 $W^3\mid p\partial J$，与 $(W,p)=1,\ j<3$ 矛盾。因此 $L\ne0$。由 $\partial L=\partial B$ 得 $\partial(LJ)=0$，从而 $p/L$ 为有理函数的平方。

写

$$
       p=H U^2,\qquad L=H V_1^2,\qquad W=Y^2,\qquad
                   h=|H|,\quad u=|U|=(P-h)/2 .
$$

$H$ 取各非零根处的共同奇偶余项，允许乘以一个 $T$ 的整数幂以兼顾零点的奇偶性。于是 $U,V_1$ 均为 Laurent 多项式。 $\partial H\ne0$，因为 $\partial p\ne0$。还有 $h\le\omega/2$。

由 $W^3\mid (p+L)(p+L+1)$，取最小首一多项式 $E$ 使

$$
                  M=E(U+V_1)/Y^3
$$

为 Laurent 多项式，这里 $E$ 只在 $Y$ 的非零根处补重数，置 $e=|E|$。在 $E$ 的根处 $H$ 是单位， $p+L$ 不消失，否则会承担 $Y^6$ 的全部重数，无需补足。因此 $E^2\mid p+L+1$，求导给 $E^2\mid (\partial H)(U+V_1)^2$，即 $E^2\mid\partial H$。所以 $2e\le h$。

由 $U\mid F_7(Y)$，

$$
                        U\mid M^2+Y(EV_1)^2 .                    \tag{2}
$$

确实 $Y^6 M^2\equiv(EV_1)^2\bmod U$ 且 $Y^7\equiv1$。右端两项的支集都在**同一中心**的两个区间内。若 $H,E$ 的区间中心分别为 $\eta,\epsilon$，这个中心是 $2\epsilon-\eta$。两区间长度的上界依次为

$$
      2e+P-h-3\le P-3,\qquad
      1/2+2e+\omega/2-h\le1/2+\omega/2 .
$$

第一项用 $Y$ 区间居中，且 $U,V_1$ 的支集都在中心为 $-\eta/2$、长度为 $u$ 的区间内。第二项对 $V_1$ 使用同中心、长度为 $(\omega/2-h)/2$ 的界。故 (2) 右端的跨度至多 $1/2+53/80=93/80$。而

$$
                   u\ge (P-\omega/2)/2=Q/4>3/2 .
$$

所以 (2) 右端为零。令 $D=M/(EV_1)$，则 $Y=D^2$，故 $D$ 是 Laurent 多项式。代回得 $U=V_1(1+D^7)$。因 $Y$ 有对称的正负两端， $D-1$ 有非零根。在该根处 $U=0,\ Y=1$，违反 $U\mid F_7(Y),\ F_7(1)=1$。这证明了第 2 节。

## 3. 非零微分与严格上界

当 $W,Z$ 同为平方时，按第 2 节把 $p,B,W,Z$ 同时开平方， $J,V$ 也随之开平方。(1) 和所有支集界在按新 $W$ 归一后不变。因而有限次后可设 $\partial W,\partial Z$ 不同时为零。

令

$$
 \begin{aligned}
    \Delta&=\partial\big((Z+Z^6)(W+W^8)\big)\\
           &=(\partial Z)(W+W^8)+(Z+Z^6)\partial W\\
           &=(pZ)^2\partial\big((Z+1)J\,W(W+1)V\big).
 \end{aligned}                                                   \tag{3}
$$

若 $\partial Z\ne0$，第二行的第一项跨度至少八，另一项至多 $6R+1\le7$，不能抵消。若 $\partial Z=0$，则第二项非零。总有 $\Delta\ne0$。

$\Delta$ 的支集包含在大小 $8+R$ 的中心区间内。由 (3)，

$$
       S=\partial\big((Z+1)J\,W(W+1)V\big)\ne0
$$

的支集包含在大小 $8-R-2P$ 的中心区间内。若 $2P=8-R$， $S$ 只能是常数。但 $\partial$ 的像只含奇数次幂，矛盾。因此

$$
                   \boxed{2P<8-R .}                             \tag{4}
$$

这里须保留 $p$ 的两端。若用最大公因子换掉 $p$，它的区间中心未必为零，不能照此排除等号。

## 4. 对普通行的两个限制

以下另设 $Q\ge4+3R$。故 $8-R-2P\le4-4R<R$，且 $R<1$。令 $X$ 的区间为大小 $x$ 的中心区间，设 $Z^iW^b\mid f(X)$， $s=iR+b>0$。于是 $x\ge s/2$。若 $x<s$，则第 3 节所有共同开平方步骤中 $X$ 也能同开。因为在每个这种步骤有 $Z^i W^b\mid\partial X$，其跨度超过 $x$。用原字母表示开方后的坐标。

* 若 $x<s$，不可能 $X^2\mid JV$。否则 (3) 中的 $S$ 含 $X^2$，其跨度至少 $2x\ge s\ge R$。若 $X\mid V$ 且 $i\ge2,\ x<2R$，也不可能。此时 $x<s$，开方后 $Z^2\mid\partial X$，迫使 $\partial X=0$，故 $X\mid S$，其跨度至少 $x\ge R$。
* 若 $x<s$ 且 $i+b\ge2$，不可能 $W^3X^2\mid G$。否则 $W^2X^2\mid\partial G$，而 $2+2x\ge2+2R>4-R/2>P$。故 $\partial G=0$。由 $pJ=F_5(Z)$ 得

$$
               p\partial J=(Z+1)^2\partial Z+J\partial B .
$$

  右侧的支集在大小 $\max(3R,j+\omega)<P$ 的中心区间内，故 $\partial J=0$。又 $(Z+1,J)=1,\ \omega<2R$ 给 $\partial B=\partial Z=0$，进而 $\partial p=0$。因为 $p$ 为平方并整除可分多项式 $F_7$ 在 $W$ 上的取值，所以 $\sqrt p\mid\partial W$。由 $P/2>1$ 有 $\partial W=0$，违反第 3 节的约定。

上述限制仅用于能按原稿全塔条件纳入实际圆且保持两端的坐标。对没有这一输入的外部行不作此假定。
