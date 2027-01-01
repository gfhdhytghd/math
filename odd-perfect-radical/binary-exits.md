# 双极点　把二进范数大于一的全部行消去

本文处理 $3\nmid N$ 的六次、十次无穷子列。采用[共同曲线](common-curve.md)、[全部来源](../odd-perfect-e6-e10/research/e6-ancestors.md)和[二进实际圆](../odd-perfect-e6-e10/research/two.md)的双极点结论。仍需题设的截断 Vojta 定理 A，维数为每次选定的有限维数。

在实际二进单位圆上，记 $\mathcal B$ 为 Gauss 范数大于一的所有行， $\mathcal U$ 为范数一的所有行。这里行包括欧拉行。已知 $q\in\mathcal U$。对 $Y\in\mathcal U$ 置

$$
               n_Y=e_{qY}+\sum_{X\in\mathcal B}e_{XY},
$$

其中 $e_{XY}$ 是实际供给的份数。取包含所标坐标的任意共同层，以下整除在特征二的 Laurent 环内成立。对每个有限集合 $I\subset\mathcal U$ 有

$$
           \boxed{\displaystyle\prod_{Y\in I}\bar Y^{n_Y}
                         \mid\bar q+1 .}                       \tag{1}
$$

这里每个 $n_Y$ 按原份数完整计入。特别地，不能只把沿途重数逐步除以各行指数。还有

$$
 \sum_{Y\in\mathcal U}n_Y[Y]=Q,\qquad
 \sum_{Y\in I}n_Y[Y]<Q.                                         \tag{2}
$$

故必有无穷多个不同的 $Y\in\mathcal U$ 从 $\{q\}\cup\mathcal B$ 收份。第 3 节说明，这些接收者所需的参数覆盖次数的奇数部分无界。第 4 节给出对主列的结果。

## 1. 参数层和约化

对正大小祖先取[固定单位参数](double-path.md)和[实际点平移](torus-orbit.md)。各层实际点为一，层间为幂映射。可以用逐次包含更多有限路径的嵌套层。每一层上每个底数两端的指数相反，两端系数都达到 Gauss 范数。沿共同子列固定所需约化和范数。确实，对数范数 $h_X$ 取非负半整数，因实际值为奇整数。对任意有限接收者集合 $J$ 有

$$
    \sum_{Y\in J} e_{XY}h_Y\le a_X h_X+{\bf1}_{X=q} .
$$

由 $h_q=0$ 和所有行从 $q$ 可达，各行范数均有界。残余系数来自固定二次域的有限剩余域。约化前需要归一化时，先除以具有相同范数的标量。以 $\widehat X$ 表示此约化，范数一时就写 $\bar X$。非零常数倍不改变以下根数。

设 $O_X=F_{a_X+1}(X)$，特别 $O_q=q+1$。归一化约化后

$$
      \widehat O_X\ \doteq\
      \begin{cases}
        \widehat X^{a_X},&X\in\mathcal B,\\
        F_{a_X+1}(\bar X),&X\in\mathcal U .
      \end{cases}                                                \tag{3}
$$

符号 $\doteq$ 表示相差非零常数。两种情形都保留完整跨度。当 $X\in\mathcal U$ 且 $X\ne q$ 时，右边在参数一处等于一。若 $Y\in\mathcal B$，则 $\widehat Y(1)=0$。因此

$$
             X\in\mathcal U\setminus\{q\},\quad Y\in\mathcal B
                           \quad\Longrightarrow\quad e_{XY}=0 . \tag{4}
$$

## 2. 固定一个点，把高层的全部原像一起计数

选一层和该层的非零剩余点 $\alpha$。对任一祖先 $X$，取还含 $X$ 的更高层，记 $d_\alpha(X)$ 为 $\widehat X$ 在 $\alpha$ 的**全部原像**上的总零阶，除以更高层上 $W$ 的跨度。定义 $d_\alpha(O_X)$ 同理。继续提升 $m$ 次幂覆盖，总零阶与跨度都乘 $m$。即使 $m$ 为偶数，重数也保证这一点。由此定义与共同高层无关，且

$$
         0\le d_\alpha(X)\le [X],\qquad
         0\le d_\alpha(O_X)\le a_X[X].
$$

所有边的有限乘积整除都能约化。所以

$$
 0\le d_\alpha(O_X)-\sum_{Y\in J}e_{XY}d_\alpha(Y)
             \le a_X[X]-\sum_{Y\in J}e_{XY}[Y] .
$$

右端是剩余商的归一化跨度。由[全部来源第 2 节](../odd-perfect-e6-e10/research/e6-ancestors.md)， $\sum_Y e_{XY}[Y]=a_X[X]$。令 $J$ 遍历接收者，得到

$$
               d_\alpha(O_X)=\sum_Y e_{XY}d_\alpha(Y).          \tag{5}
$$

对 $\mathcal B$ 中各行及 $q$ 求和。因 $\sum_X a_X[X]<\infty$，可换序，且下式中抵消的量有限。由 (3) 左边为

$$
             d_\alpha(q+1)+\sum_{X\in\mathcal B}a_Xd_\alpha(X).
$$

由 (4) 和每一列收满，右边为

$$
    \sum_{Y\in\mathcal U} n_Yd_\alpha(Y)
                    +\sum_{Y\in\mathcal B}a_Yd_\alpha(Y).
$$

于是

$$
               d_\alpha(q+1)=\sum_{Y\in\mathcal U}n_Yd_\alpha(Y). \tag{6}
$$

初始层可以选得包含 $I$ 和 $q$，此时保留 $I$ 即逐根给出 (1)。这一步不把只沿实际点的一个提升计得的次数当成全部次数。

## 3. 接收者不能有限

把 (5) 的求和改用总跨度，由同一消去得到 (2) 的等式。若某个有限集合达到等号，(1) 两边的跨度相同，商为非零单项式。但 $\bar Y(1)=1$，而 $\bar q(1)+1=0$，不可能。这证明 (2) 的严格号。

更强地，先取一个含 $q$ 的底层。若所有 $n_Y>0$ 的接收者都可在相对覆盖次数的奇数部分有界的层上表示，先把这些奇数部分的最小公倍数吸收到底层。各层用实际点平移后的幂映射，可在共同细化层比较。于是对新的底层点 $\alpha=1$，计算每个这样的 $Y$ 都只需二次幂覆盖。在特征二中一的原像只有一，故所有 $d_1(Y)=0$。但 $\bar q+1$ 为非常数且在一处消失，故 $d_1(q+1)>0$，与 (6) 矛盾。即使为选择原像不得不再升层，用全部原像的定义也不改变此计算。

## 4. 对主列的应用

首先 $p\in\mathcal U$。否则因 $p\to q$，有 $n_q\ge1$，(1) 将给出 $\bar q\mid\bar q+1$，而 $Q>0$。因此 $A$ 也是单位范数，由 $Aq=f(p)$ 知两端均保留。

若 $W,Z$ 之一在 $\mathcal B$，则 $n_p\ge1$，即 $\bar p\mid\bar q+1$。由 $\bar A\bar q=f(\bar p)$ 得 $\bar p\mid\bar A+1$。共同入口给 $Q>P$，所以 $\omega=2P-Q<P$。若 $\omega>0$， $\bar A+1$ 的跨度等于 $\omega$，矛盾。故 $\omega=0$，而 $A$ 是固定曲线上的常数，实际值是奇整数。此时

$$
                       \bar q+1=\bar p(\bar p+1).
$$

故不可能 $n_p=2$。也就是说，**两条主列至少一条范数为一，若 $A$ 非常数则两条均为一**。

在 S1 中 $W\to Z$，所以 $Z$ 一定属于 $\mathcal U$，否则由 (4) 两条都在 $\mathcal B$。若 $W\in\mathcal B$，则 $n_Z\ge1$，又 $\bar p\mid F_5(\bar Z)$ 使 $\bar p,\bar Z$ 互素，故 $\bar Z\mid\bar p+1$。于是 $\bar Z\mid\bar J+1$。若 $P>3R$，则 $[J]<R$，只能 $\bar J=1$，两端保留给 $P=4R$。

在 T20 双极点中， $\omega>0$。若 $\omega=0$，由 $Z^2\mid q+1$ 和[常数情形的小盘计算](ten-cap.md)得 $P\le2R$。于是 $2R+8+\gamma\le2P\le4R$，故 $R>4$。而 $\gamma\le\min(2R-8,12-2R)\le2$，按[两行投影](ten-projection.md)，较小者 $y$ 满足 $R/2\le y\le1+r\le2$，矛盾。因此在 T20 双极点中 $W,Z,p,q,A$ 全都在实际二进圆上为单位范数。此处没有把其他普通行的范数也一并设为一。
