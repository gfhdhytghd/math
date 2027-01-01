# F7b　两份外部输入与一条平方行

**定理。** 在[逐例题设 F7b](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md)中，若外部高次行给 $z$ 合计两份，则不能恰有一条平方行给 $z$ 供份。这包括 $t=1$ 时的三份行和 $t=0$ 时的四份行。两份外部输入可以来自同一底数，也可以来自两个不同底数。以下给出不用多项式系数表的证明。

## 1. 先确定这条行的两份输入

沿用[逐例一](finite-core.md)的记号， $e=6,\ j=2,\ b=4-t$。记这条平方行的底数为 $u$， $f(u)=Bz^b$。若它从外部高次行获得 $s$ 份输入，则逐例一 (8) 给出 $4+bs\le7-2t$，故 $s=0$。实际分母恰为 $z^2$。给分母中的 $z$ 供份的外部高次行至多两条。逐例一 (2)、(6) 给出

$$
 z>10^{40},\qquad
 M\ge5^{22}z/\sqrt2,\qquad AL<10^{-15}z .                       \tag{1}
$$

由于 $u>z^{b/2}-1>L$， $u$ 不能从 $L$ 得份，只能从 $q+1$ 收两份。故

$$
 F_7(z)=Lp^2,\quad f(p)=Aq,\quad
 q+1=d z^t u^2,\quad H=ALd,\quad
 z^t H u^2=F_7(z)+Lp+(A+1)L .
$$

置 $\ell=\sqrt L$， $Z=z^2+z+1$。由 $t+b=4$ 可把上式精确写成

$$
 \begin{aligned}
 HB&=(Z+\delta)(1+1/u+1/u^2),\\
 \delta&=\frac{z^3+z^2+z+1+Lp+(A+1)L}{z^4},\\
 0&<z\delta-1-\ell<5\ell/z .                                  \tag{2}
 \end{aligned}
$$

最后一行用 $Lp=\ell z^3\sqrt{F_7(z)/z^6}$，根号在一与 $1+2/z$ 之间，及 (1)。特别地 $I=HB-Z$ 是正整数。

若 $b=4$，则 $B$ 不是平方，因为 $u^2<f(u)<(u+1)^2$。又 $B$ 的素因子都模三余一，故 $B\ge7$， $u>2.6z^2$。由 (1)、(2) 得 $I<0.4$，矛盾。以下设 $b=3$。

## 2. 第一个整数余项迫使三次幂很大

记

$$
 r=\sqrt{z/B}=\frac{z^2}{\sqrt{f(u)}},\quad
 \Delta=I-r,\quad P=BI^2-z,\quad U=2u+1.
$$

则 $0<r\le\sqrt z$。由 (2) 可得

$$
     0<z\Delta-r-1-\ell<20(1+r^2+\ell)/z.                       \tag{3}
$$

详言之，记 $R=z^2/u$，则 $0<R-r<R/u$， $R<1.001r$。将 $I=Z(1/u+1/u^2)+\delta(1+1/u+1/u^2)$ 代入，左边的差等于

$$
 (z+1)(R-r)+z/u+zZ/u^2+(z\delta-1-\ell)+z\delta(1/u+1/u^2).
$$

各项均正。用 $u>z^{3/2}-1$ 及 (2) 逐项代入就得到 (3)。

故 $0<\Delta<3/\sqrt z$， $r>0.99I$， $z\Delta<3(I+\ell)$。由于 $P=z\Delta(I+r)/r^2$，

$$
                  0<P<7(1+\ell/I),\qquad P/z<10^{-10}.          \tag{4}
$$

定义整数

$$
            T=4IU-8z^2-4Pz+P^2,\qquad
            D=4IU+8z^2+4Pz-P^2 .
$$

由 $U^2=4Bz^3-3$，

$$
              TD=8zP^3-P^4-48I^2 .                             \tag{5}
$$

模三有 $u,p\equiv-1,\ z,B,A,L,q\equiv1,\ H\equiv-1$，所以 $I\equiv-1,\ P\equiv0,\ T\equiv-1$。特别地 $|T|\ge1$。由 $(IU)^2=4z^4+4Pz^3-3I^2$， $I<1.01\sqrt z$，知 $D>15z^2$。若 $P^3\le z$，则 (5) 右边的绝对值至多 $8z^2+z^{4/3}+50z$，不可能。因此

$$
  P^3>z,\qquad IP<8\ell,\qquad I^2<P,\qquad
  \frac{I^2P^2}{z}<64\cdot10^{-15}.                             \tag{6}
$$

第二个不等式由 (4) 得到，第三个用 $I^2<64L/P^2$ 和 (1)。此外 $0<4IU-8z^2<4Pz$，故 $|D-16z^2|<8Pz$。在 (5) 中减去 $DP^3/(2z)$ 得

$$
             \left|T-\frac{P^3}{2z}\right|<5P^4/z^2.              \tag{7}
$$

## 3. 用第二个整数抵消首项

记 $K=I(P-2)-2$。我们先证明

$$
       \left|K-2\ell-\frac{3IP^2}{4z}\right|<200IP/z .           \tag{8}
$$

确实， $r=I(1+P/z)^{-1/2}$。对 $(1+x)^{-1/2}$ 在零处展开到二阶， $x\ge0$ 的余项绝对值至多 $5x^3/16$。因此

$$
 \left|2z\Delta-IP+\frac{3IP^2}{4z}\right|< IP^3/z^2.
$$

再用 (3)， (8) 左边至多

$$
       IP^3/z^2+2\Delta+40(1+r^2+\ell)/z .
$$

这里 $z\Delta\le IP/2$，故 $\ell<IP/2$，再用 (6) 即得 (8)。

因 $P>z^{1/3}$， (8) 给出 $|K-2\ell|<IP^2/z<I$。由 $K=IP-2I-2$ 可知 $|K+2\ell-2IP|\le9I$， $|K+2\ell|\le3IP$。将 (8) 乘以 $K+2\ell$ 并估计，得到

$$
       \left|K^2-4L-\frac{3I^2P^3}{2z}\right|
                       <610I^2P^2/z .
$$

用 (7) 抵消含 $P^3$ 的项，得

$$
     |4L-K^2+3I^2T| <625 I^2P^2/z<1 .
$$

但 $K\equiv0\bmod3$，所以这个整数模三余一。矛盾。

以上两步分别使用整数 $T$ 和 $4L-K^2+3I^2T$。第二步中 $L$ 来自 $F_7(z)=Lp^2$，把 $\sqrt L$ 只当成一个有上界的实数会丢掉最后一次整数性。
