# 十二次 Pell 分支　模 $C^2$ 的消元把 $t$ 的下界提高到 $y^{17/39}$ 量级

采用[已标记行稿第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md)的全部假设，即 $(e,m,k,Z,Z_0)=(12,0,5,7,3)$。本篇适用于每个整数候选，包括 $s$ 或 $w$ 直接给 $y$ 的情形，不用 abc 或 Vojta。下界也不要求不同的供给行之间无环。

记 $g=\gcd(C,t)$， $\Gamma=\gcd(P,C)$。以下是本篇的主要结论。

$$
\begin{gathered}
 C<2.6 J t^7/g^2,\qquad h t^9>0.018 g^2 y^4,\qquad t>0.82 y^{17/39},\\
 C<\frac{0.154\,y^{29/9}}{\sqrt{Av}\,Q^{1/4}h^{5/9}g^{7/18}}
 <0.004 y^{29/9},\qquad hC\Gamma<4\cdot10^{-8} y^{53/9}.
\end{gathered}                                                     \tag{1}
$$

例如，外部四份由四个不同的平方底数各给一份时，至少有一枚底数不整除 $C$。若四份由两枚底数各给两份，且它们之间有直接供给，也至少有一枚不整除 $C$。这两条都不限制第二份输入的来源。第 5 节给出有其他供给来源时的定量结论。

## 1. 输入与记号

沿用 $f(x)=x^2+x+1$， $Cs=f(x)$， $s=tp+r$， $pJ=f(r)$， $r\in\{3^{(\nu+1)/3},-3^{(\nu+1)/3}-1\}$， $K=y^5 K_5$。在本篇中 $a$ 是辅助多项式。定义

$$
\begin{aligned}
 L&=A+1,\qquad a=t^2+t+J,\qquad E_1=Ca+2t,\qquad F=f(C)-LC^2t^2,\\
 x\mu&=CE_1r+tF-E_1,\qquad M=t\mu^2-CJ E_1^2,\\
 V&=12C^2 t^4 K^2-x^2-(2-C)x+4Cr,\qquad
 \gamma=\operatorname{sgn}(r)\sqrt{CJ/t}.
\end{aligned}
$$

由[最大公因数稿第 1 至 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_gcd.md)和[联合消元稿式 (1)](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_elimination.md)， $\mu$ 是整数， $\mu\equiv t(x+1)\pmod C$，并有

$$
\begin{aligned}
 \mu &=E_1\gamma+\delta,\quad |\delta|<1,\\
 V &=3-C+2Ct+6\gamma^2+\tfrac34C^2+4(C-1)\gamma+C\sqrt3/6+e_0,\quad |e_0|<10^{-6},\\
 g^5&\le (M^2+t^3M+t^6)/C,\qquad
 |M|<10 t^2\sqrt J\,u/(A\sqrt{Ct}),\qquad xu=F^2+CE_1 F+LC^2 E_1^2.
\end{aligned}                                                     \tag{2}
$$

由[未标记行稿第 2 至 4 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_u0.md)， $y>10^{780}$， $A\ge39$， $v\ge53$， $J,h\ge1$， $Q>1$，且

$$
\begin{gathered}
 20000J<t<0.01y/(J^{1/4}\sqrt{vQ}\,h^{5/4}),\quad t>0.87 A^2J^4v^2Q/h,\\
 0.047Jy^4<hCt^2<0.068Jy^4,\qquad h^3<0.0013 A^2J^4v,\\
 0.99\sqrt C<u<0.00003 y^4/(v h^3t^3),\quad
 Jt^2 u/C<0.00035 A^2J^4v/h^3,\qquad |M|<0.000003t|\gamma|,\\
 \Gamma<5u+16|\gamma|+13t .
\end{gathered}                                                     \tag{3}
$$

特别地 $C>470 J^{3/2}vQ h^{3/2}y^2>24000y^2$， $|\gamma|>1$。

## 2. 一个分母为 $C^2$ 的整数商

取整数 $d=(\mu-t(x+1))/C$。展开 $x\mu$ 时先用 $x^2+x+1=Cs$ 消去 $x^2$，得到

$$
  xd=t(2r-s)-t^2-J+C(ar+t-Lt^3).                              \tag{4}
$$

另用 $(x+1)^2=x+Cs$ 得到

$$
  M=t^3x+Cb,\qquad
  b=t^3s+2t^2(x+1)d+Ctd^2-J E_1^2 .
$$

将 $V=1-x+C(x+4r-s)+12C^2t^4K^2$ 代入下式，并用 (4)，有

$$
\begin{aligned}
 n&=\frac{8t^2\mu+4t^3(V-3-2Ct)-3C^2t^3-4(1+C)M-24CJt^2}{C^2}\\
  &=4\left[-2t^2(ar+t-Lt^3)+12t^7 K^2-td^2+J(4ta+Ca^2)-b\right]-3t^3 .
\end{aligned}                                                     \tag{5}
$$

右边的每一项都被 $g$ 整除，包括 $b$ 中的 $J E_1^2$。因此 $n/g$ 是整数。这个推导全程不在模 $C$ 下除以 $t$。

## 3. 确定商的符号与最小绝对值

把 (2) 代入 (5) 的分子。 $6\gamma^2$ 给出的项和 $24CJt^2$ 抵消， $E_1$ 中的 $2t$ 也与 $4(C-1)\gamma$ 中的常数部分抵消，得到

$$
 nC=8t^2(a+2t)\gamma+t^3(2\sqrt3/3-4)
             -4(1+1/C)M+(8t^2\delta+4t^3 e_0)/C .               \tag{6}
$$

由 $20000J<t$，有 $1<(a+2t)/t^2<1.00016$。后三项的绝对值之和小于 $4t^3+0.000024t|\gamma|$，所以

$$
                   7.99<\frac{nC}{t^4\gamma}<8.01 .            \tag{7}
$$

此外 $C\equiv J\equiv g\equiv1\pmod3$， $x\equiv-1$， $A\equiv0$， $r\equiv1-t$，均在模三下成立。此处 $g$ 的剩余类用到 $C$ 的素因子全都模三余一。由 $3\nmid t$ 有 $E_1\equiv F\equiv2$， $\mu\equiv0$， $M\equiv-1$， $V\equiv r$。由 (5) 两行分别得

$$
             n/g\equiv t-1\pmod3,\qquad n\equiv t^3\pmod4 .
$$

偶数 $t$ 对应 $r>0$、 $t\equiv1\pmod3$，因此 $n/g$ 是正的十二的倍数。奇数 $t$ 对应 $r<0$、 $t\equiv2\pmod3$，所以 $n/g$ 是模三余一的负奇数，至多为 $-5$。两种情况都有 $5g\le |n|$。由 (7) 得

$$
         5gC<8.01t^4\sqrt{CJ/t},\qquad C<2.6 J t^7/g^2 .
$$

再用 (3) 得 $h t^9>0.018g^2 y^4$。偶数 $t$ 时还可将 $2.6$ 换为 $0.446$。

[Lean 证书](lean/PellQuotient.lean)核对了 (4)、 $M$ 的展开、 (5) 的整除恒等式和 (6) 的代数消元。根号大小与不等式的证明见本文。

## 4. 换成只含 $y$ 的幂次界

先由 (3) 得

$$
 h^2<0.0015t/(vQ),\qquad J<(th/(0.87 A^2 v^2 Q))^{1/4}.
$$

由 (2)， $|M|+t^3\ge g^{5/2}\sqrt C$。若 $t^3\ge g^{5/2}\sqrt C/2$，则 $C\le 4t^6/g^5$。因此

$$
             0.047 Jy^4<4ht^8/g^5<0.156t^{17/2}.
$$

这已经给出 $t>0.82y^{17/39}$。否则 $|M|>g^{5/2}\sqrt C/2$，从 (2)、(3) 依次得

$$
 \begin{aligned}
 g^{5/2}/2
 &<10t^{3/2}\sqrt J\,u/(AC)
 <0.0035 A J^{7/2}v/(\sqrt t\,h^3)\\
 &<0.0038 J^{3/2}/(\sqrt Q\, h^{5/2}).
 \end{aligned}
$$

取八次方后用 $J$ 的上界，有

$$
          h^{17}<\frac{0.0076^8\,t^3}{0.87^3 g^{20} A^6 v^6 Q^7}.
$$

与 $h t^9>0.018g^2 y^4$ 联立，得

$$
       t^{156}>10^{-13}g^{54} A^6 v^6 Q^7 y^{68}.
$$

这给出同一个 $t$ 下界。接着直接用 $J$ 的上界及 $ht^9$ 的下界，

$$
 C<\frac{0.068\,y^4}{0.87^{1/4}\sqrt{Av}\, Q^{1/4} h^{3/4}t^{7/4}}
   <\frac{0.154\,y^{29/9}}{\sqrt{Av}\,Q^{1/4}h^{5/9}g^{7/18}}.
$$

最后， $|\gamma|<\sqrt{C/20000}$， $13t<0.001\sqrt C$，故 $\Gamma<5.12u$。于是

$$
 \begin{aligned}
 hC\Gamma
 &<\frac{5.12\cdot0.068\cdot0.00003\,J y^8}{v h^3 t^5}\\
 &<\frac{5.12\cdot0.068\cdot0.00003\,y^{53/9}}
 {0.87^{1/4} 0.018^{19/36}\sqrt A\, v^{3/2}Q^{1/4}h^{20/9}g^{19/18}}
 <4\cdot10^{-8} y^{53/9}.
 \end{aligned}
$$

这证明了 (1)。

## 5. 对外部四份的影响

现设 $s,w$ 都不直接给 $y$。沿用[已标记行稿第 2、5 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md)的 $\mathcal A,\mathcal B$。在 $1+1+1+1$ 中，至多一枚底数小于 $y/3$，每枚均大于 $\sqrt y-1$，故乘积大于 $y^{7/2}/28$。在 $2+2$ 有直接供给时，由该稿式 (15) 取 $Y=y^2$，两枚底数的乘积大于 $y^{7/2}/10$。两种情况下乘积均超过 $C$，所以 $\mathcal B$ 中至少一个底数的两份输入都在 $C$ 以外。

更一般地，令 $N_{\mathcal B}$ 为 $\mathcal B$ 内底数的平方乘积， $C_B=\gcd(C,N_{\mathcal B})$， $\Gamma_B=\gcd(P,C_B)$， $E_B$ 为其中不整除 $C$ 的底数乘积， $\Lambda_B$ 为整除 $C$ 且从 $P,C$ 以外得到另一份的底数乘积。按每枚底数的两份输入分类，

$$
                  N_{\mathcal B}=C_B\Gamma_B\Lambda_B E_B^2 .
$$

令 $\mathcal R_U$ 为 $\mathcal A$ 的行送往未标记集合中可达 $\mathcal A$ 各行的因子乘积，按重数计，只计第一步。该稿式 (6) 与 (1) 给出

$$
 \boxed{\mathcal R_U\Lambda_B E_B^2>
 220000\,y^{1/9}\frac{C\Gamma}{C_B\Gamma_B}.}
$$

若四份全为单份，依同稿式 (7) 还有

$$
                \Lambda_B E_B^2>
                24000\,h\,y^{10/9}\frac{C\Gamma}{C_B\Gamma_B}.
$$

若每枚底数都整除 $C$，且两份输入均取自 $P,C$，则 $\mathcal R_U>220000\,y^{1/9}$。因而需要足够大的因子乘积从未标记供给行流到仍能返回供给行的部分。现有界仍容许这种返回，也容许其他行向 $\mathcal B$ 供给，不能据此宣告全部四份矛盾。
