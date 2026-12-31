# 双极点　固定坐标之后的两层供份

沿用[固定参数稿](double-path.md)及[两条中间行的结论](balanced-roots.md)。对双极点祖先图， $x_i>0$ 为第 $i$ 个底数按 $\log W$ 归一化的大小， $a_i$ 为指数， $e_{ij}$ 为从 $i$ 给 $j$ 的实际份数。记 $m_i=a_i x_i$。使用[全部来源第 2 节](../odd-perfect-e6-e10/research/e6-ancestors.md)给出的守恒

$$
       \sum_i m_i<\infty,\qquad
       \sum_j e_{ij}x_j=m_i,\qquad
       \sum_i e_{ij}x_j=m_j .
$$

在各有限层用实二次域 $L$ 上的单位参数 $U$。沿对角子列固定所有可固定的系数。下文分组只看实际路径上固定有限次幂覆盖后的性质。

* $\mathcal F$ 包括所有系数固定的行，特别是 $q,p,Z,W$。
* $\mathcal I$ 包括系数未固定，但乘上一个标量后 Laurent 多项式可以固定的行。这类行可以写成 $X=P(U)/b$， $P$ 固定，正整数 $b\to\infty$。这由[固定参数稿第 2 节](double-path.md)的整性论证得到，只要形状已给定，就不需要指定来源。
* $\mathcal J$ 包括 $\mathcal I$ 的所有直接接收者。以下证明三组不交。其余各行合成 $\mathcal D$。

固定的性质可在更高层沿用。若需严格安排子列，依次枚举有限路径族、固定实二次域系数的多项式以及各正整数幂覆盖，逐项固定等式是否成立。每一步都只涉及有限多个行。第二组中有限个可能的有界分母也在这一步固定。

## 1. 两条不同的第一层行没有共同的接收者

先说明任意两个不同 $\mathcal I$ 行的固定 Laurent 多项式 $P,Q$ 在 $\mathbb C^\times$ 中没有公共根。在共同的单位参数层，取代数整数系数，乘固定整数不影响性质。若有公共根，去除单项式后有一个正次的 $L$ 上公因子 $H(u)$，其常数项非零。清固定分母，在实际点 $U_j$ 处得到代数整数 $H(U_j)$，其范数的绝对值整除

$$
        C\,\gcd(b_j X_j,c_j X'_j)^2,
        \qquad P(U_j)=b_j X_j,\quad Q(U_j)=c_j X'_j ,
$$

其中 $C$ 为固定正整数。这里使用 $U_j$ 是单位，且两个有理整数的 $L$ 范数是各自的平方。因 $X_j,X'_j$ 为不同素数，右边至多为 $C(b_jc_j)^2$，对数为 $o(\log W)$。但 $U_j\to\infty$，另一嵌入下为 $U_j^{-1}$，所以该范数绝对值与 $U_j^{\deg H}$ 同阶，矛盾。

反设两行有一个共同接收者。在接收者的一个非零根处取值。通过子列固定两个非一奇阶单位根 $\xi,\rho$，有无穷多组

$$
                P(u_j)=\xi b_j,\qquad Q(u_j)=\rho c_j .
$$

其中 $b_j,c_j$ 都是正整数且趋向无穷。考虑 $(P,Q)$ 在仿射平面内的像曲线。系数为实数，故它也包含 $(\bar\xi b_j,\bar\rho c_j)$。于是该不可约曲线与自己在

$$
                        (x,y)\longmapsto(\xi^2x,\rho^2y)
$$

下的像有无穷多个公共点，二者相同。这个奇阶变换在曲线的光滑完备模型上给出自同构。模型被 $\mathbb P^1$ 非常数支配，故亏格为零。其上两个坐标有相同的极点集，含一点或两点，因它们拉回时极点集都是 $\{0,\infty\}$。

若仅一点是极点，自同构在以此点为无穷的参数上是非恒等有限阶仿射变换，另有一个有限不动点。在该点两坐标同时为零。沿满射拉回即给 $P,Q$ 的公共非零根，已排除。

若有两点，奇阶变换分别固定它们。取参数 $v$ 使其为零和无穷。两个极点的各自原像都是单点，故 $v$ 拉回为 $c u^{\pm n}$。自同构为 $v\mapsto c_1 v$。在 $v$ 中第一个坐标的两端极阶相同，记为 $d$，因为在 $u$ 中有此性质。于是 $c_1^d=c_1^{-d}=\xi^2$，与 $\xi$ 为非一奇阶根矛盾。这就排除共同接收者。

同一行 $P/b$ 也不能给任一列两份。否则 $P(u)=\xi b$ 有重根，而 $P$ 的有限临界值只可能覆盖有限多个 $b$。故每个 $\mathcal J$ 的成员从整个 $\mathcal I$ **恰收一份**。

## 2. 三组之间可有的箭头

从 $\mathcal F$ 出发只到 $\mathcal F$ 或 $\mathcal I$，因为固定 Laurent 多项式的首一因子只有有限种。 $\mathcal I$ 行在任一固定非零点上的值趋向零，不能给 $\mathcal F$ 或 $\mathcal I$ 供份。这证明前三组不交。

再由[两组根等数定理](balanced-roots.md)， $\mathcal J$ 的行也不能给 $\mathcal F$ 或 $\mathcal I$ 供份。确实后者都有固定的非零根 $\beta$，而前者的 $Y(1)/Y(\beta)$ 趋向一。若存在供份， $Y(\beta)$ 是非实奇阶单位根， $Y(1)$ 却为实数。这一步只用接收者有固定根，不要求其整行系数固定。

## 3. 总大小和费用

对任意组 $\mathcal A$，令 $M_{\mathcal A}=\sum_{i\in\mathcal A}m_i$。下标 $2$ 表示只计平方行， $+$ 表示只计指数至少四的行。由第 1 节及守恒，

$$
   \sum_{j\in\mathcal J} x_j=M_{\mathcal I},\qquad
   M_{\mathcal J}\ge 2M_{\mathcal I}+2M_{\mathcal I,2},\qquad
   M_{\mathcal J,+}\ge4M_{\mathcal I,2}.
$$

因平方行不能给平方行供份， $\mathcal I$ 内平方行的全部输出都给了 $\mathcal J$ 内的高次行。对 $\mathcal F\cup\mathcal I$ 计流出入，越出它的全部份数大小正好是 $M_{\mathcal I}$。由第 2 节只有 $\mathcal D$ 能从外面给它供份，故

$$
         M_{\mathcal D}\ge M_{\mathcal I},\qquad
         \sum_{i\notin\mathcal F}m_i
                        \ge4M_{\mathcal I}+2M_{\mathcal I,2}.
$$

令 $B$ 为 $\mathcal D$ 中高次行给 $\mathcal F\cup\mathcal I$ 的份数总大小。令 $\gamma_{\mathcal F}$ 为 $\mathcal F$ 中除 $Z,W$ 以外高次行的 $\sum(a_i-2)x_i$。则外部高次费用满足

$$
             \boxed{\gamma\ge\gamma_{\mathcal F}
                   +\tfrac12 M_{\mathcal I,+}
                   +2M_{\mathcal I,2}+\tfrac12 B.}
$$

这里用高次行 $(a_i-2)x_i\ge m_i/2$，三项分别来自 $\mathcal I,\mathcal J,\mathcal D$，没有把同一供给者的两笔费用相加。若 $\mathcal I$ 为空，强连通性给出全部顶点属于 $\mathcal F$。仍需处理幂覆盖次数增长的问题。
