# 六次分支的五进工具之三 · 选盘及 $V$ 的支出

本篇和[二进选盘](e6.md)使用同一个六次分支。只处理**单极点**，假定

$$
             4/5<R\le1,\qquad Q\ge4+3R,\qquad 2P<8-R .           \tag{1}
$$

结论为

$$
\begin{gathered}
              Q\le22/5+3R,\\
  \text{普通行至多从 } V\text{ 合计取一份，且只能给 }10,\\
  \text{若取了这一份，则 } Q\le4+4/33+3R .
\end{gathered}                                                   \tag{2}
$$

这里不需要假设 $\gamma>R$。盘上的 $B$ 始终指特征零的 $A+1$。沿用 $t,z,b$ 为各盘 $p,Z,B$ 的根数，皆按盘中 $W$ 的根数归一。写 $M,a$ 为 $q,A$ 的根数，则 $2t=M+a$。

## 1. 不可能全是单位

在 $\mathbb C_5$ 对 $\{|p|\le1\}\cup\{|q|\le1\}$ 取极大闭盘。覆盖和极值规则见[分盘引理前两节](e10-disks.md)和上游 [sixS 第 2 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixs)。这里只要 $p\mid F_7(W),\ W^3\mid q+1$ 覆盖 $W$，继而由 $p\mid F_5(Z),\ Z\mid F_7(W)$ 覆盖 $Z$。 $p,q,W,Z$ 的对数范数非负， $t\le4z,\ t+z\le6$。在 $u_W>0$ 的盘， $u_p=u_q=u_A=0$。确实若 $q$ 大则 $W^3\mid q\mid f(p)$，若 $p$ 大则 $W^3\mid q+1,\ q\mid p^2$。两者均与 $p\mid W^6$ 不合。普通行如有 $V$ 输入，先按扩充条件二加入。一如 [sixSMid 第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixsmid)，这些行的底数每盘都有根且范数至少一。

假定所有主盘均有 $u_W=u_Z=0$。则处处 $z=R$， $p$ 单位时 $t\ge P$， $q$ 单位时 $M\ge Q$。当前的归一化约化给

$$
                  p\mid (Z-1)^4,\qquad pZ\mid F_7(W).
$$

这是使用五进盘的原因。

* 若 $p$ 大，则 $q$ 单位， $q\mid p^2,\ W^3\mid q+1$。因 $M>6$，违反[单位引理第 3 节](e6-five-unit.md)。
* 若 $q$ 大，则 $p$ 单位， $W^3\mid f(p)$，且 $t>3$。按同一引理第 1 节 $W'=0$。 $f$ 在特征五可分，故 $W^3\mid p'$。加上 $p$ 重根只能 $p'=0$。同一节给 $Z'=0$，三者共同开五次方后可重复，矛盾。

所以 $u_p=u_q=0$ 处处成立。正反比较得 $t=P,\ M=Q$， $B$ 的直接约化次数至多 $a=2P-Q$。此时

$$
             5R-P+a=5R+P-Q < 3R/2\le3/2 .
$$

与单位引理第 2 节冲突。故至少有一盘 $u_W$ 或 $u_Z$ 为正。

## 2. 只有 $W$ 大的盘

取 $4\le C=Q-3R$，在主盘最大化

$$
                      C u_W+3u_Z-2u_p+u_B .
$$

以下证明可以选到一张最大盘，它是 $W$ 大、 $Z$ 单位、 $B$ 直接约化为零的盘，且

$$
              C\le2t-b-3z,\qquad t-b\le4-2z/3.                 \tag{3}
$$

先说明 $u_W>0$ 时的子盘计数。若 $Z$ 大，在 $\{|W|\le1\}\cup\{|Z|\le1\}$ 上分极大子盘，若 $Z$ 单位，只分 $\{|W|\le1\}$。在含 $p$ 根者，把 $p,Z,B$ 的根数除以子盘的 $W$ 根数，记为 $m,n,d$。只大 $W$ 的情形有 $n=0$，因为在主盘约化 $p,Z$ 互素。沿用 [sixS 第 4、5 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixs) 的子盘覆盖，有 $\|p\|<1,\ \|B\|\ge\|p\|$。后一不等式可直接验证，若相反则 $W^3\mid p$。在 $W$ 单位时与 $p\mid F_7(W)$ 矛盾，在 $W$ 大时 $pZ\mid W^6$ 则使 $Z\mid p^2$，与 $Z$ 单位时 $p\mid (Z-1)^4$ 冲突。

若 $\|B\|>\|p\|$ 则 $d\ge3$。若相等则 $W^3\mid p+B$，同一标量归一化，允许恰好相消。 $W$ 大时 $p\mid B^2$。 $W$ 单位时， $D=F_7(W)/p$ 给出

$$
                           W^3\mid f(W)+BD .                    \tag{4}
$$

所以 $m-d\le3$，唯一可能的例外为 $D$ 常数且 $f(W)+BD=0$，此时 $m=6,d=2$。

双大主盘的每个此类子盘还有 $m\le4n,\ m+n\le6$。因而 $m-d\le3$，并且

$$
                        2m-d-3n<4 .
$$

当 $d\ge m/2$ 时用 $m\le24/5$ 即得。否则 $W$ 单位。 $Z$ 大时用[插值引理](e6-five.md)的 $\epsilon=0$， $Z$ 单位时用[单位引理第 4 节](e6-five-unit.md)。把各贡献按 $W$ 根数加回，未含 $p$ 根的部分贡献非正。只大 $W$ 的主盘则由 $m-d\le4$ 得 $t-b\le4(1-z/6)$，因为含 $Z$ 根的主盘剩余类至少占 $z/6$ 份 $W$ 根，与含 $p$ 根者不交。

从含 $p$ 根的子盘向上扩张， $u_B-u_p+4u_W$ 不减，理由同[二进选盘第 3 节](e6.md)。双大时可用 $u_B\ge-3u_W$。只大 $W$ 时只用 $u_B\ge-4u_W$。因此这些盘的势至少为零，允许 $C=4$ 时取等。

若 $u_W=0,\ u_Z>0$，有 $p\mid Z^4,\ pZ\mid F_7(W)$，故 $p^5\mid F_7(W)^4$。若 $p$ 大则 $u_B=2u_p$。若 $p$ 单位则 $u_B=0$，否则 $W^3\mid p(p+1)$，即 $W^3\mid p+1$，有 $t\ge3$。因此 $W'=0$，且 $W^3\mid p'$， $p$ 的不同根数至多 $6/5$，给出 $p'=0$，同时开五次方的递降矛盾。所以这类盘也给正值。

由第 1 节至少有一张非双单位盘，它的势非负。双单位盘的势非正。因此在并列最大时，选取一张非双单位的最大盘。总加权次数 $C+3R-Q=0$，只有 $p$ 带负系数，其根已覆盖。故最大盘须有 $C\le2t-b-3z$。

* 双单位盘已按选盘约定略去，因为 $u_B\le\max(0,2u_p-u_q)$。
* 只大 $Z$ 时，若 $p$ 单位， $W^3\mid p^2+p+\bar B$，其中 $\bar B$ 是 $B$ 的直接约化，次数至多 $b$。若 $p$ 大， $q\mid p^2,\ W^3\mid q+1,\ \deg q=2t-b$。两种均违反[插值引理](e6-five.md)。
* 双大已经由子盘排除。只大 $W$ 时若 $B$ 直接约化非零，则 $p\mid B^2$，故 $2t-b-3z\le3t/4\le18/5$，也不合。

因此有 (3)。

## 3. 只对 $V$ 计数

在 (3) 的盘上， $pJ=(Z-1)^4,\ pZ\mid W^6,\ W^3\mid p(p+1)$。从而 $Z\mid(p+1)^2$，即 $Z\mid (J+1)^2$，故 $J=-1$ 或 $t\le7z/2$。后者使 $C\le4+t-11z/3<4$。所以 $t=4z,\ z\le6/5$。由 $C\le4+z/3$ 得 $Q\le22/5+3R$。

若有普通行收 $V$ 且给 $W$，该行的根出现在每个 $W$ 子盘中，见 [sixUV 第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixuv)。故 (4) 中的 $D$ 非常数， $m-d\le3$。加总得

$$
                    C\le3+t-7z/2\le3+z/2<4 .
$$

故只剩给 $Z$ 的纯行。以 $l$ 记 $V$ 给这些行的合计盘内次数，照重数计。若非空，有 $l\ge z/2,\ t+z+l\le6$。按 [sixVEnd 第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixvend)，

$$
             t-b\le4-2z/3-4l/9,\qquad C\le4+z/3-4l/9 .
$$

说明其中换特征需要核对的步骤。在含 $p$ 根的子盘，若相应的局部份数 $l_0$ 大于一且 $\|B\|=\|p\|$，(4) 右边除以 $W^3$ 所得的多项式在 $D$ 根处取 $f(\zeta)/\zeta^3$，保留全部重数。这里 $\zeta$ 是对应的七次本原根。这六个值在特征五依然互异，见[有限域复算](fifth.py)。因此该商不能是常数，否则 $D$ 只能整除一条 $W-\zeta$。故 $l_0\le6(3-m+d)$，同原稿以 $m\le6-l_0$ 合并。对其余子盘只用 (4) 的次数和 $pZ\mid F_7(W)$ 及已分出的行的实际份额。

于是 $l<z$，只许一份且给 $10$。此时 $z\le12/11$，有 $C\le4+z/9\le4+4/33$，得到 (2)。
