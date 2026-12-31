# 六次分支 · 纯 $Z$ 两份行的二进递降

这里证明与 [sixVPure](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixvpure) 的纯 $W$ 两份排除相配的另一条结论。只需特征二的多项式整除。

## 1. 一个四次幂引理

设 $F_5(Z)=1+Z+Z^2+Z^3+Z^4,\ f(H)=H^2+H+1$。在特征二代数闭域的多项式环中，不存在非常数 $Z,H$ 同时满足

$$
                   Z^2\mid f(H),\qquad
                   H^4\mid F_5(Z)(Z+1)^6 .                      \tag{1}
$$

写 $Z=X^e$， $e$ 为可开的最大二幂， $X'\ne0,\ n=\deg X$。 $H$ 的不同根数至多 $5n$。首先 $Y=H^{2/e}$ 是多项式。若否，设 $H=H_1^l$，其中 $H_1'\ne0$， $l$ 为二幂， $l\le e/4$。则 $X^{2e/l}\mid f(H_1)$，故 $X^{2e/l}\mid H_1'$。加上 $H_1$ 自身各重根所需的零阶，因为 $(H_1,X)=1$，其不同根数必须严格大于 $(2e/l)n\ge8n$，矛盾。

现在

$$
                 X^4\mid f(Y),\qquad Y^2\mid F_5(X)(X+1)^6 .
$$

将 $Y$ 分为支集分别在 $F_5(X)$ 和 $X+1$ 上的两个因子。第一个因子的平方整除 $F_5(X)$，故该因子整除 $X'$，次数小于 $n$。第二个因子整除 $(X+1)^3$。因此 $\deg Y<4n$，又 $X^4\mid Y'$，所以 $Y=Y_1^2$。同理 $X^2\mid f(Y_1)$ 且 $\deg Y_1<2n$，故 $Y_1=U^2$。得到

$$
                  X\mid f(U),\qquad U^8\mid F_5(X)(X+1)^6 .      \tag{2}
$$

写 $U=U_5U_1$，两个因子按上述支集划分。对 $U_5$ 的 $m$ 重根， $F_5(X)$ 的零阶至少 $8m$，故 $X'$ 的零阶至少 $8m-1\ge7m$。这里用 $F_5$ 可分。对 $U_1$ 的 $m$ 重根， $X+1$ 的零阶至少 $\lceil4m/3\rceil\ge m+1$，故 $X'$ 至少保留 $m$ 阶。设 $d=\deg U$，合计

$$
                        d+6\deg U_5<n .                         \tag{3}
$$

于是 $d<n$， $L=f(U)/X$ 是次数 $2d-n$ 的多项式。在 $U_1$ 上 $X\equiv1$，故 $U_1\mid L+1$。但

$$
           \deg U_1=d-\deg U_5>d-(n-d)/6>2d-n .
$$

必有 $L=1$。这给 $X=f(U),\ X'=U'$，而 (3) 的逐根证明给 $U\mid X'$，与 $X'\ne0$ 矛盾。

## 2. 在主盘上的用法

在 [sixV 第 2 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixv) 那种仅 $W$ 范数大、 $B$ 的直接约化为零、 $J$ 约化为一的二进主盘上，归一化约化满足

$$
            p=F_5(Z),\quad p+1=Z(Z+1)^3,\quad pZ\mid W^6 .
$$

反设一条 $20$ 行 $H^2$ 双收 $q+1$。预先用曲线扩充条件二加入 $H$。由 $Z^2\mid f(H)$ 和 $W^3H^2\mid q+1$，盘上 $H$ 有根且范数至少为一，并有

$$
                          W^3H^2\mid p(p+1).
$$

若 $H$ 范数大，则 $Z\mid H$，与 $p(p+1)$ 在 $Z$ 的根处只有 $Z$ 本身的零阶冲突。故 $H$ 是单位， $Z^2\mid f(H)$ 仍成立。

由 $pZ\mid W^6$ 和 $W^6H^4\mid p^2 Z^2 (Z+1)^6$ 得 $H^4\mid pZ(Z+1)^6$。因 $(H,Z)=1$，这正给 (1) 的第二个整除，矛盾。

在[正文](e6.md)第 5 节，用权重 $7/3$ 选到的盘恰有上述性质。
