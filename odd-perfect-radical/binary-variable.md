# T20　含非常数 B 的二进求导

沿用[第三份稿](third-copy.md)的特征二局部记号。在普通多项式环中用普通导数，Laurent 环中用 $\partial=t\,d/dt$，都以撇号表示。设

$$
 \begin{gathered}
  pJ=F_5(Z),\quad G=p^2+p+B,\quad Z^2\mid G,\\
  5R<Q\le2P,\quad P<7R/2,\quad
  j=4R-P,\quad\omega=2P-Q .
 \end{gathered}                                                  \tag{1}
$$

这里 $p,Z,J$ 的大小依次是 $P,R,j$，Laurent 时两端中心对称。 $B$ 为非常数，大小为 $\omega$，Laurent 时它的两端也中心对称。大小均为次数或跨度除以同一正数。设 $l=P-2R$，于是 $R/2<l<3R/2$。

**结论。** 必有

$$
                       8P-Q\ge16R.                            \tag{2}
$$

特别地， $P>21R/8$。这是 $Q>5R$ 时的必要条件。用于 T20 双极点时，范数和端点条件见[二进消去式](binary-exits.md)。单极点中 (2) 只对满足 (1) 的局部盘成立，不能直接把每个盘的大小换成全局大小。

## 1. 把两个商的导数接在一起

定义

$$
 Z^2 K=G,\qquad Z^2 L=p+1+B(1+Z)J,\qquad K=pL+BZ^3.
$$

三式相容且商为多项式，见[第三份稿式 (1)](third-copy.md)。 $L$ 的大小恰为 $l$。写

$$
 U=K',\quad V=L',\quad H=U+B'L,\quad
 D=LU+(BZ)',\qquad E=B'L^2+(BZ)' .
$$

由 $p'=Z^2U+B'$ 和第三式，得

$$
   H=pV+Z^2D,\qquad D=LH+E,\qquad
   KV+D=E+Z^2(LD+BZV).
$$

因此有

$$
 \boxed{\quad
     H^2+HV+BV^2
         = Z^2EV+ Z^4\big(D^2+(LD+BZV)V\big) .\quad}            \tag{3}
$$

这里保留了 $B'L$ 项。把 $B$ 直接当作常数会漏掉它。

反设 $8P-Q<16R$。这等价于 $3l+\omega/2<2R$。又 $Q>5R$ 给 $\omega<2l-R$，所以 $l+\omega<R$。最后一句按 $l\le2R/3$ 与 $l>2R/3$ 分开，后一段用 $\omega<4R-6l$。

由 $Z^2 U=p'+B'$ 知 $U$ 大小至多 $l$， $V$ 也至多 $l$， $H$ 至多 $l+\omega$。故 (3) 左边大小小于 $2R$，只能为零。

## 2. 排除 V 非零

若 $V\ne0$，则 $T=H/V$ 满足 $T^2+T=B$，故 $T$ 是多项式，Laurent 时是 Laurent 多项式，大小为 $\omega/2$。特别地， $B'=T'$ 的大小至多为 $\omega/2$。这里必须在得到首一方程之后才能减小导数的上界。

由 (3) 得 $Z^2\mid EV$，而

$$
 \operatorname{size}(EV)\le
        \max(3l+\omega/2,\ R+\omega+l)<2R .
$$

故 $E=0$。现在 $D=LH$ 和 $H=pV+Z^2D$ 给

$$
                 T=p+Z^2LT,\qquad
                 (1+T)p=TB(1+Z)J .
$$

代入 $B=T(1+T)$ 并约去非零的 $1+T$，得 $p=T^2(1+Z)J$。这与 $p\mid F_5(Z)$ 及 $F_5(1)=1$ 矛盾。 $1+Z$ 在 Laurent 情形也不是单位，因为两端都有非零项。

## 3. V 为零时继续下降

若 $V=0$ 则 $H=0$，因而

$$
                  p'=B'(1+Z^2L)=B'\big(p+B(1+Z)J\big).
$$

括号内在每个极点的首项由 $p$ 提供，因为 $\omega+R+j<P$。普通多项式时 $p'$ 的次数小于 $P$，所以 $B'=0$。在 Laurent 环中， $p'$ 支集没有超出 $p$ 的两个端点，故 $B'$ 至多是常数，而对数参数导数没有常数项，仍有 $B'=0$。于是 $p'=0$。对 $pJ=F_5(Z)$ 求导，得 $p\mid (Z+1)^2 Z'$，而 $(p,Z+1)=1$， $P>R$，故 $Z'=0$，随之 $J'=0$。

在完美系数域内同时开平方，式 (1) 的整除和所有大小比不变。若必要可先把常数域扩张至代数闭包。有限步后正整数次数或指数跨度不能再平分，矛盾。这证明 (2)。
