# F7a　两根在主素数处相反时的逐例上界

本篇中的「相反」专指 $z$ 处的三次单位根。它是[移位稿](two-share-shift.md)中的 $\tau=-1$。这与[逐例题设 F7a](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md#f7a--a-specific-remaining-family--一组可直接接手的整数条件)在 $R,S$ 处按校正后符号定义的「反号」不同。下文对 $R,S$ 的符号和份数都没有要求。

**结论。** 在 F7a 中，若 $u+v+1\equiv0\bmod z$，则

$$
                     \boxed{BJ<4.01 z^{5/4}}.                       \tag{1}
$$

因此在该符号下， $\log_z(BJ)\ge1.266$ 的部分全部排除，包含题设特别列出的 $\log_z(BJ)\ge1.393$ 区间。这里 $z>10^{40}$。全篇逐个整数成立，不使用 abc、Vojta 或原来的 $BJ<z^{45/31}$。证明也适用于以下更宽的题设。

## 1. 两个来自平方剩余的商

沿用[实际分母稿](finite-core.md)中 $3\nmid N$ 的整数反设，用以下五个等式

$$
 \begin{gathered}
 F_7(z)=L p^2,\qquad f(p)=Aq,\qquad q+1=d z u^2 v^2,\\
 f(u)=Bz,\qquad f(v)=Jz^2 .
 \end{gathered}
$$

其中 $p,u,v$ 是不同的平方底数， $z^6,q$ 恰好整除 $N$。记 $H=ALd$，则这五行的丰度积满足

$$
                 1<\Pi=\frac{HBJ}{z^2}<1.001 .
$$

这个等式不涉及任何其他底数。以下字母 $\alpha,T,C,g,h,n,r,k$ 只在本文使用，尤其 $h$ 不指 $S$ 处的份数。置

$$
       \alpha=A+1,\quad T=\alpha L+1,\quad g=2d,\quad h=g+2 .
$$

有 $\alpha\ge2,\ g\ge4,\ g\le h\le1.5g$。由 $z\mid q+1$， $z\mid Lp+T$。令 $w=(Lp+T)/z$。将 $Lp=zw-T$ 代入 $(Lp)^2=L F_7(z)$，知

$$
  C=\frac{T^2-L}z\in\mathbb Z_{>0},\qquad
 2Tw\equiv C-L\bmod z .
$$

而 $L(p^2+p+\alpha)=Hzu^2v^2$，所以 $H(uv)^2=F_6(z)+w$。由 $u+v+1\equiv0\bmod z$ 得 $uv\equiv1\bmod z$，故

$$
        2T+C-L\equiv 2TH=gT(T-1-L)
                      \equiv-g(T+TL-L)\bmod z .
$$

因此有两个正整数 $n,r$，满足

$$
 \begin{aligned}
 nz&=2T+C-L+g(T+TL-L)\\
   &=g\alpha L^2+(h\alpha-1)L+h+C,\\
 r&=\alpha n-gC,\\
 rz&=\bigl(2\alpha^2-\alpha+g(\alpha-1)^2\bigr)L+
               g(\alpha-1)+2\alpha+\alpha C .                  \tag{2}
 \end{aligned}
$$

最后一个等式同时证明 $r>0$。再取整数 $k=rL-hC+2n$。由 (2) 和 $Cz=T^2-L$ 消去 $z$，可得

$$
             (\alpha k+C-n)L=C(C+h)-n.                          \tag{3}
$$

## 2. 三个余式

模三有 $p,u,v\equiv-1$、 $z,q,A,L\equiv1$。这里用到 $f(u)$ 的素因子模三余一及 $F_7(z)\equiv1\bmod3$。于是 $d\equiv-1,\ g\equiv1,\ h\equiv T\equiv0,\ C\equiv-1$。由 (2) 及 $k$ 的定义，

$$
            n\equiv0,\qquad r\equiv k\equiv1\bmod3 .
$$

又 $\alpha$ 和 $g$ 都是偶数，所以 $r$ 为偶数。特别地

$$
                 n\ge3,\qquad r\ge4,\qquad k\ne0 .               \tag{4}
$$

在 (3) 中乘以 $h^2$，再用 $hC\equiv2n-k\bmod L$，得

$$
        L\mid(2n-k)^2+h^2(n-k),\qquad
             (2n-k)^2+h^2(n-k)\equiv1\bmod3 .                  \tag{5}
$$

另将 $\alpha n=gC+r,\ rL=hC+k-2n$ 代入 (3) 乘以 $nr$ 所得的式子，得到

$$
 \begin{aligned}
          0&=Q_2 C^2+Q_1 C+Q_0,\\
 Q_2&=ghk+(h-r)n,\\
 Q_1&=hr(k-n)+g k^2-(2g-1)kn-(g+4)n^2,\\
 Q_0&=r(k-n)^2+(2n-k)n^2\equiv1\bmod3 .                        \tag{6}
 \end{aligned}
$$

(5) 可以在 $L$ 很大时直接给出上界。(6) 中的首项系数可能为零，后文单独处理。

## 3. 若 $H$ 小，各个整数的量级

反设 $H\le z^{3/4}/4$。下面令 $W=nr$。由 $T\le3AL=6H/g$ 有 $C/T<T/z<10^{-10}$。由 (2) 逐项估计，

$$
           nz\le17HL,\qquad rz\le12H\alpha .
$$

例如 $g\alpha L\le4H$，第一式将 (2) 右侧除以 $g\alpha L^2$，商至多 $1+1.5/L+1.5/(\alpha L^2)+C/(g\alpha L^2)<4.25$。第二式除以 $g\alpha^2L$，商小于三。由 (4) 得

$$
       L>0.7 z^{1/4},\qquad \alpha>1.3z^{1/4},
        \qquad g=\frac{2H}{(\alpha-1)L}<0.6z^{1/4}.               \tag{7}
$$

在 (2) 的第一、最后一式中分别取 $g\alpha L^2,\ h\alpha^2L$ 为主项。两者的相对误差均小于 $10^{-7}$。确实前者的余项比不超过上段给出的三项之和，后者的绝对余项比至多

$$
    \frac{1+2g}{h\alpha}+\frac{g}{h\alpha^2}
                      +\frac{1}{\alpha L}+\frac{C}{h\alpha L}.
$$

同样 $Cz/(\alpha L)^2$ 和 $\alpha Lg/(2H)$ 与一之差均小于 $10^{-7}$。乘除以上各式便有

$$
 \begin{gathered}
  \frac{C}\alpha\le1.001\frac ng,\qquad
  \frac{C}L\le1.001\frac rh,\qquad
  C>\frac{3.99H^2}{g^2 z},\qquad
  W<\frac{12.1H^3}{g z^2}.                                     \tag{8}
 \end{gathered}
$$

由 (3)，

$$
 |k|\le\frac{2n}\alpha+
            \frac C\alpha\left(1+\frac hL+\frac CL\right).      \tag{9}
$$

先用 (7) 的 $g/\alpha<1,\ h/L<2$，再用 (8) 及 $r\ge4,h\ge6$，得 $|k|\le3W/g$。由 $|k|\ge1$ 和 (8)，

$$
           g^2\le3gW<36.3 H^3/z^2 < z^{1/4}.
$$

于是 $g/\alpha<10^{-5},\ h/L<3\cdot10^{-5}$，而 $W/C<3.04gH/z<10^{-5}$。在 (9) 中再用一次，得到

$$
       C>100W,\qquad |k|\le1.01\frac ng(1+r/h)\le W/g .         \tag{10}
$$

## 4. 二次式给出的绝对上界

声称总有 $C<3W^2$。

**当 $r\le g$ 时。** 有 $|k|<2.1n/g\le0.525n$，故 $g<2.1n$。由 (5) 中的非零性， $L<7n^2+2h^2n$。所以

$$
 \frac C{W^2}<\frac7{hr}+\frac{2h}{rn}+\frac3{hnr^2}<2 .
$$

这里用了 $h\le1.5g<3.15n$，以及 $r\ge4,\ h\ge6,\ n\ge3$。

**当 $r>g$ 且 $Q_2\ne0$ 时。** 此时 $|k|,n\le W/g$ 且 $r\le W/3$。故

$$
 |Q_1|\le (2h/3g+5/g)W^2\le2.25W^2,\qquad
 |Q_0|\le(4/(3g^2)+3/g^3)W^3<W^3.
$$

由 (6)、(10) 有 $C\le |Q_1|+|Q_0|/C<3W^2$。

**当 $Q_2=0$ 时。** 令 $x=k/n=(r-h)/(gh)>-1/g$。设

$$
 P(x)=g(x-1)^2-2g+x-4 .
$$

把 (6) 除以 $n$ 得

$$
    r\big(hC(x-1)+n(x-1)^2\big)
          +n\big(CP(x)+n(2-x)\big)=0 .                         \tag{11}
$$

若 $x\le1$，则第一项非正。由凸性和两个端点， $P(x)\le -g-2$，故第二项严格负。若 $x\ge3$，则 $P(x)>x-2$，两项都严格正。因此 $1<x<3$，且 $r=h(1+gx)>gh$。

由 $P(x)\ge-2g-3$ 及 (11)，可得 $hr(x-1)\le(2g+3)n+n^2/C<3gn$。于是 $r(x-1)<3n$， $|Q_0|<7n^3$。由 (6) 中的非零性， $Q_1\ne0$。而

$$
             Q_1/n=hr(x-1)+n P(x)
$$

的分母整除 $g h^2$，这是因为 $ghx$ 为整数， $x^2$ 的系数含 $g$。故 $|Q_1|\ge n/(gh^2)$，从而

$$
             C=|Q_0/Q_1|<7gh^2n^2<\frac7g W^2<2W^2 .
$$

至此上界成立。联用 (8) 得

$$
       3.99 z^3 <3(12.1)^2 H^4\le\frac{3(12.1)^2}{256}z^3 ,
$$

矛盾。因此 $H>z^{3/4}/4$，由 $HBJ=\Pi z^2$ 即得 (1)。

## 5. 另一种符号保留什么

若 $u\equiv v\bmod z$，则 $(uv)^2\equiv u$。仍有 $C\in\mathbb Z_{>0}$。置 $U=2T+C-L,\ V=g(T+TL-L)$，同样计算给出

$$
              U+uV\equiv0\bmod z,\qquad
              z\mid U^2-UV+V^2 .
$$

此时 $z\mid U+V$ 不再由上式给出。第 1 至 4 节有关 $n,r,k$ 的结论只在 $u+v+1\equiv0\bmod z$ 时使用。

[Lean 中的多项式消元](lean/Opposite.lean)核对 (2)、(3)、(5)、(6)、(11) 用到的恒等式。逐例估计见本文。
