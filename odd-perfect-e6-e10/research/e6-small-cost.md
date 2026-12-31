# 六次分支的下段 · $\gamma<R$

沿用[正文](e6.md)的假设、参数和行型。本文处理以下两种情形。

$$
 \begin{array}{ll}
    4/5<R\le1,\quad Q<4+3R &\text{单极点或双极点},\\
    4/5<R\le1,\quad\gamma<R &\text{双极点}.
 \end{array}                                                     \tag{1}
$$

前者由 $Q\ge4+2R+\gamma$ 自动给出 $\gamma<R$。单极点全部排除，与[另一侧](e6-single-high.md)合起来覆盖 $4/5<R\le1$。双极点暂保留第 2 节末所列的一个例外。本篇仅使用原稿附有说明的二进实际圆，不另设五进 Laurent 假设。

## 1. 共同的两行表

先只用 $Q\ge4+2R+\gamma$ 和 $r\le\gamma/2<R/2$。以下会从两行表直接推出所需的 $\gamma$ 下界。
外部给两列合计至多一份，因为 $2\gamma<2R$。每条普通行的大小均大于 $r$。由 [sixSMid 第 4 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixsmid) 的上下界， $r<R\le1$ 排除 $03,30,23,32,33$。例如 $32$ 要求 $2R+1\le x\le R+1+r$。按 [sixSHigh](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixshigh) 的行型论证，每列至多一条纯行。两条混合行消掉 $W$ 后，较小者至多 $R+r$。这是[角估计](e6-spacing.md)中保留 $Z$ 的根基代价。若两条方向共线，由每列至多三份，系数约简后只有 $1,1$ 或 $1,2$，同一角估计排除。因 $R+r<\min(R+1/2,1+R/2)$，至多一条混合行合计给三份以上。

为明确三行论证的适用范围，三行都大于 $r$ 时消去两列必为精确辐角关系。由[辐角与整数递降](e6-spacing.md)第 4 节，排除恰有一项奇数及系数绝对值为 $111,112$ 的关系。用 [sixSHigh.cjs](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/sixSHigh.cjs) 的同一枚举，只剩 $01,11,21$ 或 $10,11,12$，系数绝对值为 $3,2,1$。按此顺序记大小为 $x,y,w$。有 $y\le R+r<w$，所以 $x=y$。精确关系在外部素数处给 $3c_x\le2c_y+c_w$，即 $w\ge x+2R$ 或 $w\ge x+2$。两者都与 $w\le1+R+r$ 矛盾，因为 $x\ge(1+R)/2,\ r<R/2,\ R>4/5$。

所以只剩原来的十一对，恰有一条合计给至少三份的行 $H$。

| $K$ | $K_Z$ | 行型 |
|---:|---:|---|
|0|0|$02.31,\ 11.22,\ 13.20$|
|0|1|$01.22,\ 02.21,\ 10.13,\ 11.12$|
|1|0|$01.31,\ 10.22,\ 11.21,\ 12.20$|

**表内的最低代价。** 至少有一份外部输入给了大小不小于 $R$ 的目标。确实，若有外部直接给主列，结论立得。否则用表的第一行，两个普通底数的大小都不小于 $R$，而[丰度积分母](e6-core.md)非一。若供给者为四次，按该文第 5 节，费用至少 $27R/40$ 或已达 $R$。若为六次，其大小至少 $R/6$，纳入后按第 1 节至少另付 $R/12$。八次以上或无界时也至少付 $3R/4$。这就重得 [sixS 第 2 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixs) 在此处的 $\gamma\ge27R/40$，从而

$$
   P\ge Q/2\ge2+107R/80>307/100,\qquad
   j\le213R/80-2\le53/80,\qquad v\le4-187R/80 .                 \tag{2}
$$

$[H]\ge R+1/2\ge3R/2$。外部不可能给它一份。确实六次以上或无界的代价至少 $2[H]/3\ge R$，四次按[分母估计第 5 节](e6-core.md)，供给者小于原核心最小大小时有 $\gamma\ge27[H]/40>R$，否则仅其本身已有 $\gamma\ge R$。
它不能收 $J$，且 $v<2[H]$。若给 $W$ 至少两份，还不能收 $V$。所以 $H$ 或双收 $\mathsf Q$，或为 $21,31$ 之一收 $\mathsf Q V$。

## 2. 双极点及二进双单位情形

双极点时按 [sixX 第 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 取全塔实际二进圆，使用该节的单位范数、对称两端及曲线扩充。单极点时若每张二进主盘 $W,Z$ 均为单位，就取实际点所在盘。双极点的严格上界用[保留 p 的递降](e6-laurent.md)第 3 节，单极点用原稿加强共根界。两者都有

$$
         z=R,\qquad P\le t,\qquad 2t<8-R,\qquad
         p\mid F_5(Z),\quad pZ\mid F_7(W),\quad W^3\mid G .
$$

这里和后文的 $G$ 是特征二约化 $p^2+p+B$。单极点时由实际奇整数值， $p,A,q$ 都是单位， $M=\deg q\ge Q$，故 $B$ 次数至多 $2t-Q$。双极点时 $t=P$，所有主坐标按两端跨度计， $B$ 的支持包含在以零为中心、长度 $\omega=2P-Q$ 的区间内。两种情形都有

$$
            2t-Q<4-267R/80<2R,\qquad t>3R .
$$

可用[微分规则](e6-single-high.md)第 3 节的第一段递降。Laurent 环内取对数导数，次数上界改用以零为中心的支持区间长度，零点只算非零根。具体地，当 $G'=0$ 时， $pJ'=(Z+1)^2 Z'+B'J$ 的右边支持长度小于 $t$。故 $J'=0$，继而 $B'=p'=0$，并由 $p$ 的平方根整除 $W',Z'$ 得 $W'=Z'=0$。这一步只需 $p,Z,W$ 保留对称两端， $J$ 在两端的界来自 $pJ=F_5(Z)$。开平方保持所有严格次数差。

若 $H$ 双收 $\mathsf Q$，则 $W^3 H^2\mid G$。当 $H$ 范数大时， $Z^iW^b\mid H^2$，因 $b\ge1$ 得 $W^4\mid G$，按同一递降不可能。若为单位，记其局部次数为 $d$，则

$$
      iR+b\le 2d\le2t-3<5-R,\qquad d<iR+b .
$$

于是 $W^2H^2\mid G'$ 迫使 $G'=0$，主坐标可开平方。 $Z^iW^b\mid H'$ 又迫使 $H'=0$。同时开平方给出矛盾。

若 $H$ 收 $\mathsf Q V$，则它是单位，且 $pZH\mid F_7(W)$， $Z^i\mid f(H)$。在 $1<d<2R$ 时，[sixX 第 2 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 的递降照用。 $i=3$ 时求导只保证 $Z^2\mid H'$，故仍以 $2R$ 为界。此处

$$
               1< (iR+1)/2\le d\le6-t-R<3R .
$$

先处理 $21$。另一条行 $T$ 为 $02$ 或 $11$，只能双收 $\mathsf Q$。确实， $02$ 不收 $V$，且外部已给 $Z$ 后余量小于 $R$。 $11$ 的外部余量小于 $2R-1\le(1+R)/2$，而 $v-[H]\le 7/2-267R/80<(1+R)/2$。二者均不能取 $J$。

若 $T$ 范数大，仍有 $W^4\mid G$。若是单位，令其局部次数为 $a$。从 $W^3 H T^2\mid G$ 有

$$
       R+1\le2a\le2t-3-d<9/2-2R,\qquad a<1+R\le2.
$$

因此 $W^2T^2\mid G'$ 迫使 $G'=0$，再用 $a$ 严格小于 $T$ 的两列输出，仍可同时开平方，矛盾。

**$31$ 的范围。** 若 $H$ 为 $31$ 行且收 $\mathsf Q V$，单极点由[五进论证](e6-31.md)排除。双极点尚需处理 $2R\le d\le6-t-R$，因而 $R\le320/347$。同伴为 $01$ 或 $02$。其中 $02$ 不能双收 $\mathsf Q$，因为上述 $T$ 的论证仍适用。它也不能收 $J,V$ 或双收外部，故只能收 $\mathsf Q\mathsf E$。

## 3. 其余单极点的来源

以下必有 $Q<4+3R$。若 $H$ 双收 $\mathsf Q$，单看 $W^3 H^2\mid q+1$，就有 $Q\ge3+iR+b$。排除 $13,22,31$。只剩

* $12$，同伴 $20$ 或 $11$。其余 $\mathsf Q$ 不足 $2R-1$，其余外部也不足同伴的大小。
* $21$，同伴 $02$ 或 $11$。其余 $\mathsf Q$ 不足 $R$，其余外部也不足同伴的大小。

同伴都不能收 $J$。故同伴 $T$ 必双收 $V$，且只能为 $11$ 或 $20$。以下称此为情形甲。另有情形乙， $H$ 为 $21$ 或 $31$，收 $\mathsf Q V$。

## 4. 存在大 $W$ 盘

取 $u_W$ 最大盘，若 $u_W>0$，有 $t\ge P,\ 2t-a\ge Q,\ u_p=u_q=u_A=0$， $a$ 为 $A$ 根数比。由 $t\le4z$ 及实际从 $V$ 扣除的份数，

$$
 \begin{array}{lll}
  \text{甲，} T=11 & t+2z\le5 & t\le10/3,\\
  \text{甲，} T=20 & t+3z\le6 & t\le24/7,\\
  \text{乙}        & t+2z\le11/2 & t\le11/3 .
 \end{array}                                                     \tag{3}
$$

若 $B$ 直接约化非零，则 $W^3\mid G,\ p\mid W^6$ 给 $p\mid B^2$，使 $Q\le3t/2$，不合。所以 $G=p(p+1)$。

**乙。** 因 $H\mid W^6$ 且 $W\mid f(H)$， $H$ 不能为单位。故

$$
             Z^2W\mid H^2,\qquad W^3H\mid G,\qquad pZH\mid W^6 .
$$

若 $Z$ 单位，[sixX 第 4.2 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx) 的取余给 $t\le29z/12$，故 $t\le319/106<307/100$。若 $Z$ 大，则同一节在 $p$ 根处的逐点重数矛盾照用。

**甲。** 设 $H$ 的行为 $ib=12$ 或 $21$。若 $Z$ 单位， $H$ 范数大，则

$$
            Z^{i+(3+b)/6}\mid p+1,\qquad
                       Z^{11/6}\mid 1+Z+J .
$$

分数指数按每个根的零阶理解。后式由 $pJ=F_5(Z)$ 得，右边非零因 $J\mid F_5(Z)$。所以 $t\le13z/6$。与 (3) 合并给 $t\le\max(13/5,78/31)<307/100$。若 $Z,H$ 均为单位，则 $H$ 与 $pZ$ 互素，故

$$
                   iz+b\le2\deg H\le t-z/2 .
$$

于是 $t>2z$（ $12$ 时用 $z\le(6-t)$ 和 $t>3$ 即有 $z<4$）。按 [sixSMid 第 3 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixsmid) 的平方递降， $21$ 不可能， $12$ 只能有 $t=24/5$，与 (3) 冲突。

若 $Z$ 大，在 $p$ 的每个 $m$ 重根， $Z,W$ 的阶 $l,k$ 满足 $l\ge m/4,\ k\ge5m/24$。 $H$ 范数大时要求 $m\ge il+(3+b)k$，不合。单位时 $H^2\mid p+1$，且 $f(H)$ 的阶至少为 $il+bk>m/2$。如 [sixX 第 4.1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/e6.md#sixx)， $D=(p+1)/H^2$ 非常数且 $p\mid f(D)$。故 $4\deg H\le t$。但 $2\deg H\ge iz+b>t/2$，用 $z\ge t/4$ 和 (3)，矛盾。

## 5. 只有大 $Z$ 盘可用

现在所有 $W$ 均为单位，取 $u_Z$ 最大的盘，假定 $u_Z>0$。由有限树比较 $z\le R$。有

$$
               p\mid Z^4,\quad pZ\mid F_7(W),\quad
                      p^5\mid F_7(W)^4 .
$$

若 $p$ 大， $q$ 单位则 $q\mid p^2,\ W^3\mid q+1,\ \deg q\ge Q>49/8$，违反[加权余式第 4 节](e6-binary.md)。若 $p$ 单位而 $q$ 大，则 $t\ge P>3,\ W^3\mid f(p)$。 $p\mid W'$ 给出 $W'=0$，继而由 $W^3\mid p'$ 和 $p$ 的不同根数至多三得 $p'=0$。只保留 $p,W$ 的两项整除可同时开平方，矛盾。

余下 $p,q$ 都是单位， $t\ge P$， $B$ 的直接约化次数为 $\beta$（约化为零时按零），有

$$
             2t-\beta\ge Q,\quad t\le4R,\quad
                       W^3\mid G=p^2+p+B .
$$

甲乙的 (3) 在本盘仍成立。乙还多保留 $H\mid G,\ pZH\mid F_7(W)$。因为 $H\mid F_7(W)$ 且给 $W$ 一份， $H$ 大不可能。单位时 $Z^2\mid f(H)$ 给 $(H,p)=1$。所以 $G$ 与 $F_7(W)$ 在 $p$ 根以外的公因子次数至少为 $z+1/2\ge t/4+1/2$。

在余式论证中只保留 $p,W,B$。乙的最后一条公因子界也能保留，因为若三者都是平方，两个多项式和其最大公因子都是平方，去掉 $p$ 根部分后仍然如此。故可同时开平方至 $p',B'$ 至少一个不为零。每次均有 $W'=0$，因为 $p^5\mid F_7(W)^4,\ t>3$。

写 $s$ 为 $W$ 能开的最大二幂。若 $s=2$，按[加权余式第 1、2 节](e6-binary.md) 的第一种分解和式 (4)，有 $u<1/2,\ d<7/2-t<43/100$，末项次数

$$
                 \beta+2d+1<8-Q<3 .
$$

所以同样在 $Y=1$ 处矛盾。若 $s\ge4$，按该文第 2 节取 $M=(p'+B')/W^3$。 $WB'^2+M^2$ 若非零则次数至少 $2t-18/5$。但

$$
    1+2\beta\le1+4t-2Q<2t-18/5 ,
$$

最后只需 $t\le4R,\ Q\ge4+107R/40,\ R\le1$。故有 $p'=(1+(\sqrt W)^7)B'\ne0$，特别 $t>7/2$。由 (3) 排除甲。

乙的公因子次数至少 $t/4+1/2$，其不同根不超过 $(6-5t/4)/4$，因为 $F_7(W)$ 是四次幂， $p$ 根的完整重数至少 $5t/4$。因此 $G'$ 至少消失

$$
                    3+t/4+1/2-(6-5t/4)/4>t
$$

阶。这里 $W^3\mid G'$ 且与公因子互素，最后一步用 $t\le11/3$。但 $G'=(\sqrt W)^7B'\ne0$ 且次数小于 $t$。这也矛盾，证毕。
