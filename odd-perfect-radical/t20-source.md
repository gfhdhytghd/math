# T20 中的两份都来自 q + 1

采用[十次上段 T20](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/OPEN_CASES.md)的无穷子列输入。 $Z^2\mid A(q+1)$，两条不同平方行 $H,L$ 各给 $Z$ 一份。按大小排成 $x=[H]\ge y=[L]$。本篇证明

$$
                  \boxed{Z\nmid A,\qquad Z^2\mid q+1.}
$$

适用于 T20 全部两千个编号，允许任意 $h,k,i$ 和两条行的任意来源。结论排除表内共同的一个子分支，单凭它不表示两千个编号都已解决。

## 1. 较小的一行和余式的大小

反设 $A=ZA_1$。仍写 $pJ=F_5(Z)$。由[整数余式](../odd-perfect-e6-e10/research/e10-source.md)第 1 节有

$$
             Z\mid f(J),\qquad Q\le 2R+P.                       \tag{1}
$$

结合 $2R+8+\gamma\le Q$ 和 $2P\le\min(6R+1,20)$，得

$$
       8+\gamma\le P,\qquad \gamma\le2,\qquad
              R\ge (15+2\gamma)/6 .
$$

由[单列投影](ten-projection.md)第 4 节， $R/2\le y\le1+r\le1+\gamma/2\le2$。因此 $(15+2\gamma)/6\le R\le2+\gamma$，即 $\gamma\ge3/4$， $R\ge11/4$。设 $j=[J]$，则

$$
              j=4R-P\ge R-1/2>2\ge y\ge R/2 .                 \tag{2}
$$

## 2. 两个模三余数的冲突

因 $Z\mid f(L)$ 且 $Z\ne3$，由 (1) 可取 $v=L$ 或 $v=-1-L$，使 $J\equiv v\bmod Z$。置

$$
              D=\frac{J-v}{Z},\qquad C=\frac{f(L)}Z .
$$

由 (2) 可知 $J>|v|$ 最终成立，故 $D,C$ 为正整数。令 $d=[D],\ s_1=[A_1]$。有

$$
\begin{aligned}
 d&=3R-P,\qquad s_1=2P-Q-R,\qquad
 d+s_1=2R+P-Q\le2-\gamma ,\\
 y+d+s_1&\le3-\gamma/2<R,\qquad d+s_1\le5/4<y,\qquad
 [C]=2y-R<y.
\end{aligned}                                                    \tag{3}
$$

现在使用第二份 $Z$。由 $pJ\equiv1+Z\bmod Z^2$，将 $GJ^2=(p^2+p+1+A)J^2$ 展开可得

$$
       Z^2\mid f(J)+Z(2+J+A_1J^2).
$$

代入 $J=v+DZ$ 和 $f(v)=f(L)=CZ$，并用 $v^2\equiv-v-1\bmod Z$，得到

$$
               Z\mid C+(2D+1-A_1)v+D+2-A_1 .                  \tag{4}
$$

由 (3)，右边各项的绝对值均为 $o(Z)$，故该整数最终为零。又 $C+D+2+A_1=o(|v|)$，所以 $2D+1-A_1$ 只能为零。由此

$$
                    C=D-1,\qquad A_1=2C+3.
$$

但 $p,L$ 是模三余二的平方底数， $A_1,C$ 分别整除 $f(p),f(L)$。这两数的所有素因子都模三余一，因此 $A_1\equiv C\equiv1\bmod3$。上式却给 $A_1\equiv2\bmod3$。矛盾。证毕。

推导中没有使用 $C$ 与 $W$ 互素，也没有使用 $H,L$ 中任何一条给 $Z$ 两份。
