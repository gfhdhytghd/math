# 十次　十一进根的整组计数

本篇给出一条有局部前提的次数界。使用[共同曲线](common-curve.md)上的 $p,Z,W$，以及 $p\mid F_5(Z),F_{11}(W)$。证明只用这两个多项式整除，不用 $Z$ 列或 $W$ 列的其他付款人。下面的局部前提尚未对全部曲线证明，故本篇不直接改变两表的排除数。

## 1. 条件和结论

在十一进**非分歧**有限扩张上，假定能取如下参数之一。

* 单极点用多项式， $Z,W$ 系数整，首项均为单位。
* 双极点用 Laurent 多项式， $Z,W$ 系数整，两个端项均为单位，支集的两个端点互为相反数。

写 $n$ 为 $W$ 的次数，双极点时为指数跨度。大小用次数或跨度除以 $n$。于是 $[W]=1,[Z]=R,[p]=P$。把 $p$ 乘以常数使其系数整且至少有一个单位。由 Gauss 范数的乘法性和 $p\mid F_5(Z),F_{11}(W)$，其端项也都是单位，约化保留大小。单极点这里只要求保留最高次项。下文的根在单极点时取全部有限根，在双极点时取非零有限根。

设

$$
           5R>12,\qquad 2P>4R+1,\qquad \frac45P>R+2 .        \tag{1}
$$

则通常次数界 $2P\le6R+1$ 可加强为

$$
 \boxed{\displaystyle 6R+1-2P\ \ge\
 \min\left\{\frac29\left(\frac45 P-R-1\right),\
             \frac{11}{100}P-\frac3{22}R-\frac1{10}\right\}.} \tag{2}
$$

例如 $R=3$ 时，(1) 范围内有 $P\le 21460/2321$，约为 $9.246$。旧界为 $9.5$。第 6 节在 $W$ 约化可分时另给统一的 $33P\le95R$。

## 2. 同一个剩余类内的根必须整组保留

用横线表示约化。对 $\bar p$ 的一个根 $\alpha$，有 $\bar W(\alpha)=1$。令 $`s=\operatorname{ord}_\alpha(\bar W-1)`$。则

$$
                      \operatorname{ord}_\alpha\bar p=10s .     \tag{3}
$$

在非分歧扩张中取 $\alpha$ 的整提升 $a$，写 $t=a+u$。对双极点情形先将 $F_{11}(W)$ 乘以 $t$ 的适当次幂清除负指数，在此盘内它是单位因子。约化后在 $u=0$ 的重数为 $10s$。常数项的赋值恰为一，因为 $W(a)\equiv1\bmod11$， $F_{11}(1+11b)\equiv11\bmod121$。在此处作 Hensel 分解，分出约化为 $u^{10s}$ 的首一因子，其余因子在零点为单位。该首一因子是 Eisenstein 多项式，在此非分歧域上不可约。因此只要 $p$ 在这一盘有根，就要用尽整盘的重数。这里不假设 $\bar W-1$ 无重根。

设 $d$ 是使 $\bar W=w^d$ 的最大十一幂， $w$ 的形式导数非零。在剩余域的代数闭包内，有

$$
                        \bar Z=z^{11d}.                         \tag{4}
$$

否则 $\bar Z=z_0^a$，其中 $a\le d$ 是十一幂且 $z_0$ 导数非零。每个 $\bar p$ 根处 $z_0$ 的值是五次本原单位根。对 $z_0$ 求导，在这些点至少消失 $10s/a-1$ 阶。这样的点数至多为 $n/d$，故 $Rn/a\ge Pn/a-n/d$，即 $P\le R+1$，违反 (1)。双极点求导可用 $t\,d/dt$，它在非零点不改变这些比较。

## 3. 约化一个二重消失式

下文撇号在单极点取 $d/dt$，双极点取 $t\,d/dt$。由两条原始整除，

$$
    p^2\mid 11W' Z(Z^5-1)-5Z' W(W^{11}-1).                     \tag{5}
$$

这是因为右边等于 $ZW$ 乘上 $(Z^5-1)(W^{11}-1)$ 与两个对数导数之差的乘积。在两个函数零阶相同时极部相消，否则零阶之和减一仍至少为指定公共阶的两倍。

取公共标量，使 $11W', Z'$ 经同倍缩放后都整，且至少一个有单位系数，约化分别记作 $C,D$。则 $\bar p^2$ 整除

$$
      E=C\bar Z(\bar Z^5-1)-5D\bar W(\bar W-1)^{11}.            \tag{6}
$$

这里整除的转移用本原的 $p$ 和 Gauss 范数。 $C=0$ 不可能，否则每个 $\bar p$ 根处 $D$ 至少消失 $9s$ 阶，故 $R\ge9P/10$。 $D=0$ 也不可能，否则因 $\bar p$ 与 $\bar Z$ 互素， $2P\le1+4R$。 $E$ 不恒零，单极点时第一项次数至少 $6Rn$，第二项至多 $(R+12)n$。双极点时比较两项的跨度，第一项至少 $6Rn$，第二项至多 $(R+12)n$。两者均用到 $5R>12$。

记

$$
        F=\bar W D/C,\qquad
        U=\frac{\bar Z(\bar Z^5-1)}{5(\bar W-1)^{11}} .
$$

由 (4)， $U$ 是 $11d$ 次幂。我们证明 $F$ 也是。若否，写 $F=H^a$， $a\le d$ 为十一幂， $H'\ne0$。在每个 $\bar p$ 的根处令 $`r=\operatorname{ord}_\alpha C`$。式 (6) 及 (3) 给

$$
             \operatorname{ord}_\alpha(U^{1/a}-H)\ge(9s-r)/a .
$$

把 $H=B_1/B_2$ 写成既约分式。单极点时分子、分母次数分别至多 $(R+1)n/a,\ n/a$。双极点时可以保留 Laurent 形式，分子、分母跨度有同样上界。对后者，约分后各自的非零根重数被 $a$ 整除，分式中的单项式幂也可开方。求导时 $U^{1/a}$ 消失。因此非零的 $B_1' B_2-B_1 B_2'$ 在该点的零阶至少

$$
                (9s-r)/a-1+2\operatorname{ord}_\alpha B_2 .
$$

必须同时计算原分子、分母的共同因子，才能用尽次数上界。

在特征十一中，若 $a=1$，直接用 $C^2F'$，在每一点至少消失 $9s+r-1$ 阶。若 $a>1$，将 $C$ 和 $\bar W D$ 写成 $C=L B_2^a,\ \bar W D=L B_1^a$，其中 $L$ 为共同因子， $B_1,B_2$ 互素。这时原来的分子次数与分母次数之和预算可以扣掉 $2[L]/a$。在双极点下 $[L]$ 只计非零根，单项式可并入 $L$。上式中 $`-r+2a\operatorname{ord}_\alpha B_2\ge-\operatorname{ord}_\alpha L`$，对所有点求和至多损失 $[L]$。于是

$$
   \frac9{10}P-\frac{a}{n}\#\{\alpha\}\le R+2-[L]\le R+2 .
$$

由 $s\ge d$， $a\le d$，(3) 又有 $a\,\#\{\alpha\}/n\le P/10$，违反 (1)。因此 $F=H^{11d}$，且

$$
                        E=C\,J^{11d}                            \tag{7}
$$

其中 $J$ 是有理函数，允许有极点。这里把 $D$ 的相对导数份额与 $C$ 一起处理，未假设二者就是约化后的导数。

## 4. 两类剩余根的费用

令 $\Delta=6R+1-2P$。 (6) 的次数或跨度至多 $(6R+1)n$，所以扣掉 $\bar p^2$ 后还有至多 $\Delta n$ 个零点，按重数计。对 $\bar p$ 根 $\alpha$ 写 $s=dS$， $S\ge1$，并记

$$
      r_\alpha=\operatorname{ord}_\alpha C/d,\qquad
      l_\alpha=(\operatorname{ord}_\alpha E-20d S)/d .
$$

有 $l_\alpha\ge0$，由 (7) 还知 $l_\alpha-r_\alpha-2S\in11\mathbb Z$。故

$$
                      l_\alpha\ge(22-4S-2r_\alpha)/9 .         \tag{8}
$$

确实若 $2S+r_\alpha\ge11$ 右边非正，否则 $l_\alpha\ge2S+r_\alpha\ge2$。令 $\rho=d\,\#\{\alpha\}/n$，对 (8) 求和并用 $\sum_\alpha r_\alpha d\le n$，得

$$
                     9\Delta\ge22\rho-2P/5-2 .                 \tag{9}
$$

对 $w$ 的根 $\beta$ 记其重数为 $b$，令 $`r_\beta=\operatorname{ord}_\beta C/d,\ c_\beta=\operatorname{ord}_\beta D/d`$。由 $F$ 是 $11d$ 次幂， $b+c_\beta-r_\beta\in11\mathbb Z$。故

$$
     \operatorname{ord}_\beta E/d\ \ge\ \min(r_\beta,b)
                \ \ge\ (11-b-c_\beta)/10 .                    \tag{10}
$$

若 $r_\beta\ge b$，用 $b\ge1$，否则用 $b+c_\beta-r_\beta\ge11$。因 $w$ 的根与 $\bar p$ 的根不交，(10) 可另行求和。设 $\tau$ 为 $w$ 的不同根数乘 $d/n$。对 $w$ 求导，分别计 $w$ 的重根和 $\bar p$ 根处的 $S-1$ 次消失，由 $w'\ne0$ 得

$$
          \tau\ge P/10-\rho,\qquad
          \Delta\ge(11\tau-1-R)/10 .                           \tag{11}
$$

## 5. 两种情形

若 $z'\ne0$，由 $F_5(z)^{11d}$ 被 $\bar p$ 整除，在每个 $\alpha$ 处 $z'$ 的消失阶至少为 $10S/11-1$。因此 $R/11\ge P/11-\rho$。代入 (9) 得 $\Delta\ge2(4P/5-R-1)/9$。

若 $z'=0$，则 $F_5(z)$ 的所有重数都是十一的倍数，有 $\rho\le4R/121$。代入 (11) 得

$$
                 \Delta\ge 11P/100-3R/22-1/10 .
$$

这证明 (2)。若在两个极点情形把 Laurent 多项式整体开幂，所用的总次数始终按原来的 $n$ 归一，已开出的 $d$ 也已乘回。

## 6. 约化后的 W 导数非零

现在 $\bar W'\ne0$。由 (4) 有 $\bar Z'=0$。非分歧假设使 $Z'$ 的所有系数都被十一整除。因此 (6) 可以取 $C=\bar W'$，此时 $d=1$。记 $t$ 为 $\bar W$ 中重数不被十一整除的不同根数除以 $n$。这些点上 $r_\beta=b-1$，故 $c_\beta\ge10$。其余 $\bar W$ 根处 $r_\beta\ge b$。于是 $\bar W$ 的根已在 $E$ 中占用至少 $(1-t)n$ 阶，且

$$
 \frac1n\sum_{\alpha} r_\alpha\le t,\qquad
 10t+\frac1n\sum_\alpha (r_\alpha\bmod11)\le R .                \tag{12}
$$

第二式用到在 $\bar p$ 的根处 $D$ 和 $C$ 的重数模十一相同。

在 $\alpha$ 处 $r_\alpha\ge S-1$。下面的费用只用非负整数。令 $a=r_\alpha\bmod11$，则

$$
                    2S-l_\alpha\le7r_\alpha/3+a/3 .            \tag{13}
$$

若 $r_\alpha\le2$，由 $S\le r_\alpha+1$ 得 $r_\alpha+2S<11$，左边非正。若 $3\le r_\alpha\le10$，则 $2S\le2r_\alpha+2\le8r_\alpha/3$。若 $r_\alpha\ge11$，直接用 $2S\le 2r_\alpha+2<7r_\alpha/3$。因此由 (12) 和 (13)，

$$
 \Delta\ge1-t+P/5-7t/3-(R-10t)/3=1+P/5-R/3 .
$$

整理得 $33P\le95R$。此节所加的条件只用于最后这个更强的估计。
