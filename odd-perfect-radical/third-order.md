# 十次外部行的乘法阶不能被三整除

在 [T01、T11](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/OPEN_CASES.md) 中令 $T^a$ 是给 $Z$ 一份的外部高次行。仍采用 $5R>11$ 及相关的无穷子列入口。上一节的[大列定理](large-columns.md)已排除 $a\to\infty$。本篇对固定指数只用实际整数、整数 abc 和两项初等间距估计。

**结论。** 必有 $\operatorname{ord}_Z(T)=a+1$ 且 $3\nmid a+1$。特别地， $a=8,14,20,\ldots$ 一律排除。没有假定 $T$ 仅给 $Z$ 或仅给主列，也没有假定它从 $q+1$ 收份。

## 1. 一条由外部行产生的整数

写 $t=[T]$， $d=\operatorname{ord}_Z(T)$，可取子列固定 $d$。有 $d\mid a+1$，且 $d>1$，否则趋于无穷的 $Z$ 整除固定的 $a+1$。于是 $Z\mid F_d(T)$， $R\le(d-1)t$。若 $d$ 是真因子，则 $a+1\ge3d$，故 $\gamma\ge(a-2)t\ge3R$，与

$$
       \gamma\le\min(4R-7,12-2R)\le\frac{34}{19}R                 \tag{1}
$$

矛盾。因此 $d=a+1$。更精确地， $Z\mid\Phi_d(T)$， $R\le\varphi(d)t$。

反设 $3\mid d$。因 $a\ge4$，必有 $d\ge9$。令

$$
                U=T^{d/3},\qquad u=[U]=dt/3 .
$$

则 $Z\mid f(U)$，且 $f(U)\mid F_d(T)$。由 $3\nmid N$ 有 $U\equiv T\equiv-1\bmod3$。所有平方行的输出，包括 $f(U)$，都不能含 $T$。用 $r'$ 表示去掉 $T$ 后的外部高次底数的根基大小。于是

$$
 R/2\le u,\qquad 2r'\le\gamma-(d-3)t\le\gamma-2u,\qquad
        r'\le15R/38<R/2,\qquad u\le17R/19<R .                    \tag{2}
$$

普通行 $X$ 给 $Z$ 一份或多份时，与 $U$ 不同。由 $Z\mid(X-U)(X+U+1)$ 知 $x=[X]\ge R$。对 $X^3=1+(X-1)f(X)$ 用整数 abc，得

$$
                       x\le R+1+r'<2R .                          \tag{3}
$$

最后一步用 $R>11/5$。这里 $U$ 只用于分解，并未将 $T$ 已支付的一份重复计入。

## 2. 九次单位根的单独界

若 $d=9$，则 $F_9(T)=f(T)f(T^3)$。两个因子的所有素因子都模三为一，故均不能进入平方列。 $q$ 从 $p$ 收满，其余可用列仅有 $Z,W$ 及去掉 $T$ 的外部高次列。对

$$
                  T^9=1+(T-1)F_9(T)
$$

用整数 abc，扣去 $T,T-1$ 的根基，各至多为 $t$，得 $7t\le R+1+r'$。由 $2r'\le\gamma-6t$ 及 (1)，

$$
                20t\le 2R+2+\gamma\le\min(6R-5,14).
$$

若 $u=3t\ge2R/3$，则 $40R/9\le6R-5$ 给出 $R\ge45/14$，而 $40R/9\le14$ 给出 $R\le63/20$。二者冲突。因此 $u<2R/3$。只分别对 $f(T)$ 和 $f(T^3)$ 估计会损失这一步所需的根基界。

## 3. 不可能给双份

若 $Z^2\mid f(X)$ 且 $u<2R/3$，由[三阶移位](large-columns.md)得 $x\ge2R$，违反 (3)。这已处理 $d=9$。

余下 $d\ge15$ 且 $u\ge2R/3$。由 $(d-3)t\ge12u/5$ 及 (1) 得

$$
       \frac85 R\le\gamma,\quad R\ge35/12,\quad
       u\le\frac{85}{114}R<\frac34R,\quad
       r'\le\left(\frac{17}{19}-\frac45\right)R=\frac9{95}R .
$$

[四阶移位](../odd-perfect-e6-e10/research/e6-spacing.md)给 $x\ge3R/2$。然而 $R+1+r'<3R/2$，仍违反 (3)。移位引理只需 $U$ 为正整数、 $U\equiv-1\bmod3$ 以及相应整除，无须 $U$ 为素数。

## 4. 不可能有两条不同的单份

两种分配都要求至少两份普通输入。由第 3 节，只能有两条或更多不同普通行各给一份。取其中两条 $X_1,X_2$，同时考虑 $U$。有 $r'<u<R\le\min(x_1,x_2)$。按[大列定理第 3.3 节](large-columns.md)，用两列投影消去 $Z,W$ 的带符号赋值时，余项范数的根基至多为 $W^{r'+o(1)}$。因此每个固定关系都给出精确角关系， $U$ 的角严格占优，余下两行给 $Z$ 各一份又不能有关系。矛盾。

这个证明包含 T01 的全部三种拆分和 T11 的一行、两行两种拆分。它不把 $a\equiv0,4\bmod6$ 的其余固定指数列作已排除。
