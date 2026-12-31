# 逐例一　实际分母与常数

**适用范围。** 用 [Issue 3 逐例题设](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md) 的 F5、F7a、F7b 记号。下面都对单个整数证明，不用 abc、Vojta 或无穷子列归约。

设 $N$ 为奇完全数， $3\nmid N$ 且 $\operatorname{rad}(N)^2\ge N$。欧拉素数为 $q$。若 $a_X=v_X(N)$，记 $X$ 行的输出为 $F_{a_X+1}(X)=1+X+\cdots+X^{a_X}$，丰度为 $h_X=F_{a_X+1}(X)/X^{a_X}$，另记 $f=F_3$。每一列从所有行一共恰好收 $a_X$ 份，且没有自供。欧拉分解及根基不等式给出

$$
 a_q=1,\quad q\equiv1\bmod4,\quad
 D_*=\prod_{a_X\ge4} X^{a_X-2}<q .
$$

确实只有欧拉素数的指数能小于二，且 $`D_*`$ 为平方，不等于素数。每个平方行底数都模三余二， $f(X)$ 的每个素因子都模三余一，故平方行之间不能供给。

## 1. 逐例大小下限

以下使用 Ochem 与 Rao 的 [奇完全数下界](https://www.lirmm.fr/~ochem/opn/opnf.pdf#page=1) $N>10^{1500}$ 及[定理 2](https://www.lirmm.fr/~ochem/opn/opnf.pdf#page=2) $\Omega(N)-2\omega(N)\ge51$。后者的 $\omega$ 表示不同素因子数， $\Omega$ 计重数。写 $H=\prod_{a_X\ge4} X^{a_X}$，则 $`H\le D_*^2<q^2`$。全部平方行所需的输入只能由 $q$ 和高次行给出，这些行的丰度积至多二。因此

$$
           N\le 2(qH)^2<2q^6,\qquad
           q>10^{249},\qquad \sum_{a_X\ge4}(a_X-2)\ge52.          \tag{1}
$$

本节对 $3\nmid N$ 的整个反设成立。

## 2. 重复供给者

设 $e=4$ 或 $6$，且有互异的精确素数幂 $p^2,q,z^e$，满足

$$
 F_{e+1}(z)=Lp^2,\qquad f(p)=Aq,\qquad z\nmid A,\qquad
 t=v_z(q+1)\in\{0,1\},\qquad M=D_*/z^{e-2}.
$$

由 (1)， $M\ge5^{48}$。由 $q\le f(p)<2p^2<4z^e$，及 $f(p)>z^{e-2}M$，有

$$
 z>10^{40},\qquad p>10^{15}z^{(e-2)/2},\qquad
 LAM<1.001z^2 .                                                    \tag{2}
$$

末式由 $LAM=F_{e+1}(z)(1+1/p+1/p^2)M/q$ 得到。以后用到 $e=6$ 时可取 $p>z^2$。

若 $t=1$，由 $Lp^2\equiv1\bmod z$ 及 $p^2+p+A+1\equiv0\bmod z$ 得

$$
 zT=(1+(A+1)L)^2-L,\qquad
 T\in\mathbb Z_{>0},\qquad L\mid F_{e+1}(T).                      \tag{3}
$$

后一个整除用 $zT\equiv1\bmod L$ 及 $F_{e+1}$ 的互反性。由此 $AL>\sqrt z/3$，并且 $9A^2 L^{2-1/e}\ge z/(e+1)^{1/e}$，因为 $L\le(e+1)T^e$。

## 3. 分母、分子与实际供给者

取给 $z$ 供份的所有其他平方行 $x_i^2$，写

$$
 f(x_i)=C_i z^{b_i},\qquad b_i\ge1,\qquad z\nmid C_i .
$$

将 $p,q,z$ 和这些 $x_i$ 称为核心。令外部高次行给 $z$ 共 $j$ 份，给 $x_i$ 共 $s_i$ 份。由输入守恒和模三限制，

$$
 \begin{aligned}
 t+j+\sum_i b_i&=e,\\
 \ell_i=v_{x_i}(L),\qquad u_i=v_{x_i}(q+1),\qquad
 \ell_i+u_i+s_i&=2 .
 \end{aligned}
$$

于是有如下精确等式， $D$ 即题目的 $D_0$。

$$
 \begin{aligned}
 \Pi&=h_p h_q h_z\prod_i h_{x_i}=\frac{A U \prod_i C_i}{D},\\
 U&=\frac{L(q+1)}{z^t\prod_i x_i^{\ell_i+u_i}},
 &D&=z^j\prod_i x_i^{s_i}.
 \end{aligned}                                                       \tag{4}
$$

$U$ 是恰含一份二的正整数。分子和分母互素，因为 $p,q$ 已收满， $L$ 中无 $z$，全部 $x_i$ 的实际输入已经逐份除去。 $1<\Pi<2$，故 $D>1$，且 $D\Pi$ 是模四余二的整数。每个 $x_i>z^{b_i/2}-1$，故 $\Pi<1.001$。例如至多九个因子，每个都小于 $1+10^{-18}$。特别有

$$
              2A\Big(L/\prod x_i^{\ell_i}\Big)\prod C_i
                         \le D\Pi<1.001D.                         \tag{5}
$$

对于 $\ell_i>0$ 还可用 $x_i\mid F_{e+1}(C_i)$。事实上 $z$ 模 $x_i$ 的阶是 $e+1$，除非 $x_i=e+1$，而大小下限已排除该例外。又 $C_i\equiv z^{-b_i}\bmod x_i$，且 $1\le b_i\le e$， $e+1$ 是素数。

## 4. 计入外部的指数

取实际给 $D$ 中各列供份的不同高次行集合 $\mathcal T$，同一行只取一次，记 $k=|\mathcal T|$。初步有 $k\le j+\sum s_i\le2e\le12$。 $D$ 整除这些行的输出之积。故

$$
 \frac{M^2}{D}\ \ge\
 \frac12\prod_{Y\in\mathcal T}Y^{a_Y-4}
             \prod_{\substack{a_Y\ge4\\Y\ne z,\ Y\notin\mathcal T}}
                         Y^{2(a_Y-2)}
 \ \ge\ \frac{5^{48-2k}}{2}.                                    \tag{6}
$$

这里第一步用丰度积至多二，第二步用 (1)，不需要固定任何供给指数。由 (2) 及 $k\le12$ 得 $D<10^{-15} z^4$。每份都给大于 $0.99\sqrt z$ 的底数，所以 $j+\sum s_i\le7$。再用 (6) 及 (3) 得到

$$
 \boxed{\quad D<10^{-22}z^4,\qquad
               t=1\ \Longrightarrow\ D<10^{-21}z^3 .\quad}      \tag{7}
$$

更准确地，置 $w=2j+\sum_i b_i s_i$，有

$$
               w\le 7-2t .                                      \tag{8}
$$

确实 $D\ge0.99^7 z^{w/2}$。例如 $t=1$ 时 $j\le2$，若 $j=2$ 则只有零份额外输入或一条 $b_i=1$ 的行从外部再收一份。 $t=0$ 时 $j\le3$。同源、异源、单行重复多份和任意高指数都已计入 (6)。

## 5. 可删去的平方行

若有 $s_i=2$，可从核心中删去这行。它不从其他核心行收份，只向核心给出 $b_i$ 份 $z$。所以删去后的最简分母恰为 $Dz^{b_i}/x_i^2$。可同时删去任意多条这样的行。对于保留的行，(4)、(5) 依旧成立， $j$ 增加删去的份数。此时 $j$ 不再只来自高次行，故 (6) 至 (8) 应对原分母使用，不能把删去的平方行改称高次行。
