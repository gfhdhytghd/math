# 十二次 Pell 分配　补给最大底数的两条最短路径

沿用[已标记行稿第 1、3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md)的全部条件。该稿证明，最大底数 $T$ 从 $q$ 收一份，另一份来自一条已标记平方行 $\ell^2$，存在从 $s$ 或 $w$ 到 $\ell$ 的严格下降路径。这里只限制路径恰有一条边的情形。两个估计都允许 $\ell$ 再给 $y$ 供份，也允许 $s$ 或 $w$ 直接给 $y$ 供份。

**逐个整数的结论。** 记 $f(X)=X^2+X+1$， $F_s=f(s)/p$， $F_w=f(w)/s$。有

$$
\begin{array}{c|c|c}
\text{路径} &\text{余因子下界}&\ell\text{ 的范围}\\ \hline
s\to\ell\to T &F_s/\ell>0.999 T^{1/8}
  &\sqrt T-1<\ell<0.0031T/y^{115/72}\\
w\to\ell\to T &F_w/\ell>36 y^{71/36}
  &0.62 T^{4/7}<\ell<0.033T/y^{71/36}
\end{array}
$$

特别地，若 $\ell\ge0.0031T/y^{115/72}$，则从 $s,w$ 到 $\ell$ 的任何路径都至少经过一条其他的已标记行。若 $\ell\le0.62T^{4/7}$，则直接来源中可以去掉 $w$。证明只用整数恒等式、整除和大小估计。

## 1. 两个二次式的消元

给定首一二次整数多项式 $a,b$ 和整数多项式 $Q(U,V)$。若正整数 $D$ 同时整除 $a(u),b(v),Q(u,v)$，则

$$
 D\mid\prod_{a(\zeta)=0,\ b(\rho)=0} Q(\zeta,\rho).
$$

乘积按重根计。证明可先在 $\mathbb Z[U,V]/(a(U),b(V))$ 中取乘以 $Q$ 的矩阵。行列式即该乘积，伴随矩阵说明它属于 $Q$ 生成的理想。代入 $u,v$ 即得。此论证也适用于合数 $D$。当一个首一多项式含有分母三而 $3\nmid D$ 时，可在 $\mathbb Z[1/3]$ 中同样计算，最后检查乘积是整数。

## 2. 从 $s$ 直接给份

由 $s=tp+r$ 和 $f(r)=pJ$ 得

$$
 F_s=2ts+t+J-t^2p,\qquad
 (F_s-J-t^2p)^2+t^2(3-4Jp)=0 .
$$

后一式用 $(2s+1)^2+3=4pF_s$。设 $F_s=n\ell$，令 $L=A+1$，并取

$$
 a(U)=f(U),\qquad b(V)=V^2+V+L,\qquad
 Q(U,V)=(nU-J-t^2V)^2+t^2(3-4JV).
$$

对 $D=\gcd(f(\ell),p^2+p+L)$ 可用第 1 节，且 $T\mid D$。行列式为奇数。确实 $n,J$ 为奇数， $L$ 为偶数，模二时 $b$ 的根为 $0,1$， $a$ 的根都在 $\mathbb F_4\setminus\mathbb F_2$，而 $Q$ 的值为 $(\zeta+1+t(\rho+1))^2$，不可能为零。由 $|\rho|=\sqrt L$，得到

$$
 D^{1/8}\le n+J+t^2\sqrt L+t\sqrt{3+4J\sqrt L}.                    \tag{1}
$$

因此若 $\ell$ 还给 $y$ 供 $i$ 份，左端可以取 $(Ty^{\min(i,5)})^{1/8}$。

下文使用[二阶商稿式 (1)、(3)](pell-quotient.md)和[小余数稿式 (7)](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_delta.md)。其中 $y>10^{780}$， $A\ge39,\ v\ge53$， $20000J<t<0.01y/\sqrt v$， $A<y^{6/11}$， $v<y^{6/13}$。由 $T>2\sqrt3 s,\ Cs=f(x),\ x>y^{12}/v$ 得

$$
 C<\frac{0.154y^{29/9}}{\sqrt{Av}},\qquad
 T>3x^2/C>y^{187/9}/v^{3/2}>y^{20}.                            \tag{2}
$$

故 (1) 右端除 $n$ 外三项之和小于 $10y^{25/11}<0.001 T^{1/8}$。由 $F_s<0.30tT$ 和 $T^{1/8}/t>100y^{115/72}v^{5/16}$ 得第一行结论。

## 3. 从 $w$ 直接给份

设 $F_w=m\ell$。由 $4s=4w+2+C-F_w$ 与 $sF_w=f(w)$ 有

$$
 F_w^2-(4w+2+C)F_w+4f(w)=0.
$$

在模 $T$ 下 $3w^2=1$， $f(\ell)=0$。第 1 节给出

$$
 T\ \Bigm|\ \prod_{\zeta^2+\zeta+1=0,\ \rho=\pm1/\sqrt3}
 \big[3m^2\zeta^2-3(C+2)m\zeta+16+12\rho(1-m\zeta)\big].          \tag{3}
$$

先乘两个 $\rho$ 对应的因子即得整数系数，故总乘积为整数。每个因子的虚部为 $-3m(m+C+2+4\rho)\operatorname{Im}\zeta\ne0$。若 $m\ge C$，已有 $m>24000y^2$。若 $m<C$，每个因子的绝对值小于 $6.1Cm$。用 (2) 得

$$
 m>\frac{T^{1/4}}{6.1 C}>
 \frac{3^{1/4} A^{5/8} v^{1/8}}{6.1\cdot0.154^{5/4}}\,y^{71/36}
 >36y^{71/36}.
$$

于是 $\ell=F_w/m<1.17T/m$ 给出所需上界。

反过来，记 $d=f(\ell)/T$。在模 $\ell$ 下 $dT=1$， $w^2=-w-1$，故由 $f(T)=3w^2$ 得

$$
 3d^2w+4d^2+d+1\equiv0\pmod\ell .
$$

用 $f(w)\equiv0\pmod\ell$ 消去 $w$，得到

$$
 \ell\mid 13d^4+5d^3+6d^2+2d+1.
$$

因而 $\ell\le27d^4$。再用 $\ell>\sqrt T-1$， $d<1.001\ell^2/T$ 得 $\ell^7>T^4/(27\cdot1.001^4)$，即所述下界。这里的下界只用三条边 $w\to\ell\to T\to w$ 和 $f(T)=3w^2$，与 $C$ 的估计无关。

以上没有排除表内的中间区间。若 $\ell$ 的输入来自更长的路径，则不能把 $F_s/\ell$ 或 $F_w/\ell$ 当作整数。
