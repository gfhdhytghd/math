# 六次　双极点下不可能由 Z 给 W 三份

取[六次入口](six-cross.md)的 S0b 双极点情形。下文证明

* **$\lambda=3$ 全区间排除**，允许三在实二次域内分歧。
* $\lambda=2$ 且三不分歧时，只须考虑 $g=K_Z=2,\ m_Z=0$。
* $\lambda=1$ 或 $2$ 时，都有下述非三倍重数条件 (3)。

这里仍只排除无穷反例子列。先在三进实际单位圆除去坐标的三次幂，再比较可分部分的导数。第一项不需要对 $Z$ 列的付款人作额外假设。

## 1. 两个三幂必须相同

按[三进稿第 1 节](three-fibres.md)取共同的 Laurent 参数。各主坐标在三进实际圆上范数都是一，两端均保留。对实际点为三进单位的整数商也可直接约化。写 $n$ 为 $W$ 的未归一跨度，则 $\bar Z,\bar p$ 的跨度为 $Rn,Pn$。有

$$
             \bar p\bar W^\lambda\mid F_5(\bar Z),
             \qquad \bar p\mid F_7(\bar W).
$$

在剩余域的代数闭包中写 $\bar Z=z^b,\ \bar W=w^d$，其中 $b,d$ 各是三的幂，允许一，且 $\partial z,\partial w$ 均非零。这里 $\partial=u\,d/du$。在非零点计算， $F_5,F_7$ 均可分。

若 $b>d$， $\bar p$ 的不同根数至多 $4Rn/b$。在 $\bar p$ 的各个根处， $F_7(w)$ 的总零阶至少 $Pn/d$。逐点求导至多各损失一阶，故

$$
             n/d\ge Pn/d-4Rn/b,\qquad P\le1+4R/3.
$$

但 $P\ge R+2+\gamma/2$ 且 $R<3$，矛盾。

设 $d>b$。对 $w$ 的任意非零根 $\alpha$，记其重数为 $m$，则 $F_5(z)$ 在此处的阶至少 $\lambda md/b$，这个下界是三的倍数。若函数的阶恰好等于该下界，求导不会损失一阶，因为首项的导数为零。若阶更大，损失一阶仍达到该下界。因此 $\partial z$ 在这里至少消失 $\lambda md/b$ 阶。这给出 $R\ge\lambda$，单靠这一步尚不足以处理 $\lambda=1,2$。再看 $\bar p$ 的根，它们与 $w$ 的根不交。 $F_7(w)$ 的不同根数至多 $6n/d$，而这些点上 $F_5(z)$ 还须支付至少 $Pn/b$ 个零点。故

$$
                P\le R-\lambda+6b/d\le R-\lambda+2 ,
$$

仍矛盾。于是 $b=d$。

## 2. 三份和两份的区别

现在 $\bar W^\lambda\mid F_5(\bar Z)$ 给出 $w^\lambda\mid F_5(z)$。当 $\lambda=3$ 时，在 $w$ 的每个 $m$ 重根处， $\partial z$ 至少消失 $3m$ 阶，理由同上。求和得到

$$
                   Rn/d\ge3n/d ,
$$

这与 $R<3$ 冲突。证明没有使用三不分歧，也没有把三次幂的形式导数当作非零。

对 $\lambda=1,2$ 分别记

$$
   N_W=\frac dn\,\#\{\alpha\ne0:3\nmid\operatorname{ord}_\alpha w\},
   \qquad
   N_Z=\frac dn\,\#\{\alpha\ne0:3\nmid\operatorname{ord}_\alpha z\}.     \tag{2}
$$

在 $w$ 的零点， $\partial z$ 至少支付 $(\lambda-N_W)n/d$ 阶，在 $z$ 自己的零点还须支付 $(R-N_Z)n/d$ 阶。两组点不交。于是

$$
                         \boxed{N_W+N_Z\ge\lambda .}            \tag{3}
$$

若三不分歧，因 $m_W>0$，由[三进稿第 2 节](three-fibres.md)， $\bar W$ 的非零根重数全为偶数。因此 $N_W\le1/2$。若 $m_Z>0$，同样有 $N_Z\le R/2$。这两个上界在 $\lambda=2$ 时会给 $R\ge3$，故 $m_Z=0$。由 $g\le2$ 和[外部份数界](six-cross.md) $K_Z\le2$，必有 $g=K_Z=2$。此时 $N_Z\ge3/2$。

## 3. 与其他条件合用

在 $\lambda=2,\ g=K_Z=2$ 时，由[四组插值](six-interpolation.md)及同列两份费用，

$$
     5R/4\le\gamma\le7/2,\qquad
     \gamma\le\min(6R-8,8-2R,\max(4R-5,2-R)).
$$

由 $R>1$ 和 $5R/4>2-R$ 得 $20/11\le R\le32/13$。此外 $Z\nmid A$，因为若 $Z\mid A$ 则 $\omega\ge R$，但 $\gamma+\omega\le7/2<9R/4$。所以 $Z^2\mid q+1$。这些限制也适用于单极点上同一分配，推导只用了该分配本身和两种极点都成立的界。三进重数的前两节仍限于双极点。
