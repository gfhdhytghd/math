# 双极点　两个主列在实际二进圆上都保留两端

在 $3\nmid N$ 的六次、十次无穷子列中，采用[共同曲线](common-curve.md)、[全部来源](../odd-perfect-e6-e10/research/e6-ancestors.md)和[二进消去式](binary-exits.md)的共同假设，含题设的截断 Vojta 定理 A。取双极点分支。**在全部 S、T 分配中， $W,Z,p,q,A$ 在实际二进单位圆上都具有范数一，且保留完整的两端。** 不要求 $A$ 非常数，也不要求三在分裂域中不分歧。因此 $J=F_5(Z)/p,\ J_2=F_{e+1}(W)/p$ 和从中分出的实际素数因子都可直接约化。

## 1. 范数预算与大小预算

继续用[二进消去式](binary-exits.md)的 $\mathcal U,\mathcal B$，分别表示范数一和范数大于一的正大小祖先。已知 $q,p\in\mathcal U$， $W,Z$ 至少一个在 $\mathcal U$，且只要一个在 $\mathcal B$ 就有 $\omega=0$。记 $x_i=[X_i]$， $\eta_i$ 为以二为底的对数 Gauss 范数。它在 $\mathcal B$ 中为正半整数。每条行的指数是 $a_i$，其给另一条行的实际份数记作 $e_{ij}$。由[实际圆的范数不等式](../odd-perfect-e6-e10/research/two.md)，

$$
          \sum_{j\in\mathcal B} e_{ij}\eta_j
                      \le a_i\eta_i+{\bf1}_{i=q}.               \tag{1}
$$

特别地， $q$ 给 $\mathcal B$ 至多两份。其余 $\mathcal U$ 中的行不能给 $\mathcal B$ 供份。对 $\mathcal B$ 中每条行定义

$$
                    G_i=\sum_{j\in\mathcal U} e_{ij}x_j .
$$

由每条行的输出大小守恒和各列恰好收满，在 $\mathcal B$ 内抵消所有内部份数得

$$
             \sum_{i\in\mathcal B}G_i
                  =\sum_{i\in\mathcal B} e_{qi}x_i .             \tag{2}
$$

两边都只对大小求和，绝对收敛由 $\sum_i a_i x_i<\infty$ 保证。本篇不会对全图的 $\eta_i$ 假定可和。

反设一个主列在 $\mathcal B$。它给 $p$ 一份，所以左边只计高次行就已有至少 $P$。设 $M$ 为 $\mathcal B$ 中所有高次底数大小的一个共同上界。若 $i\in\mathcal B$ 为高次行， $x_i\le M\le2M\eta_i$。若为平方行，因平方行不会给其他平方行供份，它在 $\mathcal B$ 内的所有输出都给了高次行。于是

$$
         2x_i-G_i
             \le 2M\sum_{j\in\mathcal B}e_{ij}\eta_j
             \le 4M\eta_i .
$$

因此 $e_{qi}x_i\le2M e_{qi}\eta_i+G_i$，这里用 $e_{qi}\le2$。对来自 $q$ 的全部份数相加，由 (1)、(2) 得

$$
   \boxed{\displaystyle P\le
       \sum_{i\in\mathcal B,\ a_i\ge4}G_i\le2M.}                 \tag{3}
$$

只在有 $q$ 输入的平方行上扣过 $G_i$，其余平方行的项非负。式 (3) 也解释了为什么不能把一条很大的平方行直接当成任意大的可用输入。

## 2. 第一条主列 W

写 $s=(e-2)/2$。共同入口给

$$
 P\ge R+s+\gamma/2\ge R+s+r,\quad
 P\le\min(4R,e),\qquad r\le\min(3R-s,e-s-R).
$$

于是 $P>2$ 且 $P>2r$。后一式只需 $r<R+s$，在 $R<s$ 用 $3R-s<R+s$，在 $R\ge s$ 用 $e-s-R=s+2-R<R+s$。若 $W\in\mathcal B$，则 $Z\notin\mathcal B$，可取 $M=\max(1,r)$，与 (3) 矛盾。

## 3. 第二条主列 Z

反设 $Z\in\mathcal B$，于是 $W\notin\mathcal B$。取 $M=\max(R,r)$，由上节与 (3) 得

$$
              R+s+r\le P\le2R,\qquad R\ge s+r .                 \tag{4}
$$

给 $Z$ 供份的任一平方行至多给一份。否则由[单份与重复份](simple-shares.md)得 $2R\le x_i\le1+r$，违反 (4)。又因 $\omega=0$，由[两种极点下的常数界](constant-disks.md)知 $g\le1$。故 $q$ 至多给 $Z$ 一份。

现在重算 (2) 的右边。若 $q$ 只给 $\mathcal B$ 一份，则高次行收这份时最多提供 $R$。若一条平方行收这份，扣去它的 $G_i$ 后，由[单份界](simple-shares.md)有

$$
                         x_i-G_i\le R+r .
$$

这是因为单份之和至少 $x_i$，其中所有给 $\mathcal U$ 的单份都已扣除，留在 $\mathcal B$ 内的单份目标只有 $Z$ 和外部高次列。两种情况都不够 $P$。零份由 (2) 立即排除。

只剩恰好两份。每份接收者的 $\eta_i$ 都是 $1/2$。若接收者是平方行，则由 (1) 它至多给 $\mathcal B$ 两份，且其中给 $Z$ 至多一份。故

$$
                   2x_i-G_i\le R+r.
$$

即使两份都给外部高次列且同源重复，也有 $2r\le R+r$。因此每份来自 $q$ 的平方行输入，扣掉 $G_i/2$ 后至多为 $(R+r)/2$。若 $q$ 对这条行有两份，只扣两次半份。外部高次行每份至多为 $r$，也不超过 $(R+r)/2$。只有 $Z$ 可达到 $R$，而它最多收 $q$ 一份。于是由 (2) 得

$$
                     P\le R+(R+r)/2 .
$$

与 (4) 合并给 $R\ge2s+r$。六次时 $R<3<4$，十次时 $R\le6<8$，均矛盾。

## 4. 可直接使用的整除

因此 $W,Z\in\mathcal U$。 $p,q,A$ 的结论已由[二进消去式](binary-exits.md)给出。非欧拉行的实际输出以及它的正整数因子在实际点都为奇数，故有限分解中的每一因子范数至少为一。输出范数为一时，每一因子都有范数一。由相乘后两端保留，各因子也保留两端。特别地，可以在同一实际二进圆上同时使用

$$
       \bar p\bar J=F_5(\bar Z),\qquad
       \bar p\bar J_2=F_{e+1}(\bar W),\qquad
       \bar A\bar q=f(\bar p).
$$

这里没有对 $q+1$ 的所有因子作相同断言。若 $e=6,\nu=1,\ h=2$，还有 $P>3$。确实[六次单份稿](six-simple.md)给 $R>4/5,\ \gamma\ge1/2$，所以 $P\ge R+2+\gamma/2>3$。由[常数界第 4 节](constant-disks.md)，这时 $\omega>0$。
