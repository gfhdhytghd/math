# 特征十一的二次求导与两个余式

这是 [十次分稿](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e10.md#tenwzeroz) 的一个独立加强。只涉及代数闭域上的多项式，适用于零交叉。原稿对一个次数至少为 $3S$ 的十一次幂因子给出 $a>25S/22$。下面在相同的多项式条件下得到 $a>21S/11$。

## 1. 命题

在特征十一的代数闭域上， $f(X)=X^2+X+1$， $F_5(X)=1+X+\cdots+X^4$。以下变量已开去 $p,G$ 的最大共同十一幂，故 $p',B'$ 不同时为零。假定

$$
 pJ=F_5(Z),\quad B=A+1,\quad G=p^2+p+B,\quad
 A\Pi\mid G,\qquad Z^2\mid\Pi,\qquad Z'=\Pi'=0 .
$$

记

$$
 m=\deg p>0,\quad S=\deg Z>0,\quad a=\deg B>0,
 \quad L=\deg\Pi\ge3S.
$$

则

$$
               a>L-3c\ge L-12S/11\ge21S/11,                    \tag{1}
$$

其中 $c$ 是 $p'/p$ 的既约分母次数。这里 $A\Pi\mid G$ 是乘积整除，允许 $A$ 与 $\Pi$ 共根。命题用于 $a<2m$，下文以此为假设。没有规定 $p$ 和 $\Pi/Z^2$ 必须互素。

例如 $Z,H$ 均为单位且开方后 $Z'=H'=0$，就可取 $\Pi=Z^2H$。若 $H$ 的范数大而 $Z$ 为单位，则约化有 $Z\mid H$，可取 $\Pi=Z^3$。双收时相应取 $Z^2H^2$ 或 $Z^4$。在这几种情形下， $Z^2H^b\mid q+1$ 和 $G=A(q+1)$ 保证乘积整除。这里的 $b$ 是一或二。

## 2. 消去 $p$ 的一次项

$4S\ge m$。因 $Z$ 是十一次幂， $F_5(Z)$ 的不同根数至多 $4S/11$。故 $c\le4S/11$。若 $p'=0$，则 $\Pi\mid G'=B'\ne0$，命题已得。否则写

$$
 \frac{p'}p=\frac{U}{C},\quad (U,C)=1,\qquad
 u=\deg U<c=\deg C,\quad
 T=B'C-2BU,\qquad P_1=pU-T=2UG-CG' .
$$

因 $\Pi'=0$，有 $\Pi\mid P_1,P_1'$。再消元一次得

$$
    \Pi\mid D=C(UT'-TU')-TU^2.
$$

事实上 $D=-CU P_1'+(CU'+U^2)P_1$。故若 $D\ne0$，由 $\deg T<a+c$ 得 $L<a+3c$。

以下仅需排除 $D=0$ 且 $a\le L-3c$。由 $A\Pi\mid G$ 有 $a+L\le 2m$，故 $a+c<m$。 $T$ 不能为零，否则 $Z^2\mid pU$ 违反 $(p,Z)=1$ 和 $u<c\le4S/11$。

## 3. 恒零情形的三个次数约束

若 $D=0$，则 $(T/(pU))'=0$，即 $T/(pU)$ 是有理函数的十一次幂。 $C$ 的根恰是 $p$ 的重数不被十一整除的根，各为单根。在这样的点， $U$ 不为零， $T$ 的阶同余于 $p$ 的阶， $J$ 的阶同余于其相反数，均非零模十一。所以 $C^{11}\mid TJ$，从而

$$
                         10c<a+4S-m .                          \tag{2}
$$

第一节的指定因子还满足

$$
                              L<2a+2c .                        \tag{3}
$$

确实， $N=T^2+TU+BU^2$ 被 $\Pi$ 整除，次数小于 $2a+2c$。若 $N=0$，则 $t=T/U$ 满足 $t^2+t+B=0$，为多项式。 $t/p$ 是十一幂，故可写成 $p=C_1 v^{11},\ t=C_1 w^{11}$，其中 $C_1'\ne0$，并有 $2\deg t=a<2m$。这给出 $f(t)Z^2\mid(p-t)(p+t+1)$，违反上游 [tenUzeroZSplit 第 1 至 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e10.md#tenuzerozsplit)。

最后证明

$$
                          11a\le4m+13u-2L .                   \tag{4}
$$

令 $P_2=UG-P_1=p^2U+T+BU$。由

$$
  \left(\frac{T+BU}{p^2U}\right)'=0
$$

知 $P_2/(p^2U)$ 也是十一幂。该恒等式由 $t'=tU/C$ 与 $B'=(t+2B)U/C$ 直接得到。对每个三次本原根 $\xi$，令

$$
   E_\xi=\frac{P_2+(p/\xi)P_1}{\Pi}
         = U\frac G\Pi+\left(\frac p\xi-1\right)\frac{P_1}{\Pi}.
$$

它是多项式， $E_\xi/(p^2U)$ 是有理函数的十一幂。由于 $\deg T<a+c<m$，最高次项来自 $(1+1/\xi)p^2U$，故 $E_\xi\ne0$，次数为 $2m+u-L$。

在 $A$ 的每个 $j$ 重根 $z$，有 $p(z)=\xi$，因为 $A\mid G$ 给 $A\mid f(p)$。写 $n=\operatorname{ord}_z(p-\xi)\ge j$， $b=\operatorname{ord}_z U$，则 $b\ge n-1$。由于 $A\mid G/\Pi$，由 $P_1/\Pi=2UG/\Pi-C(G/\Pi)'$ 有

$$
    \operatorname{ord}_z E_\xi\ge \min(b+j,n+j-1).
$$

若 $b\ge j$，当然 $`\operatorname{ord}_z E_\xi\ge11(j-b)`$。否则 $b=j-1=n-1$，右侧严格大于 $b$。而该阶同余于 $b$ 模十一，仍至少为 $11(j-b)$。每个 $A$ 根只在对应的一个 $E_\xi$ 上计数，合计

$$
             11(a-u)\le 2(2m+u-L).
$$

这就是 (4)。

## 4. 合并

由 (3)(4) 和 $u<c$ 得 $15L<8m+48c$。由 (2)(4) 得 $97c<44S-7m-2L$。消去 $c$ 得

$$
                1551L<440m+2112S\le3872S,
$$

与 $L\ge3S$ 矛盾。故 (1) 成立。

以上所有次数不等式齐次，可以乘以同一开方次数与同一盘归一化比例。单点零阶与同余计算则必须在开方后、乘回之前进行。
