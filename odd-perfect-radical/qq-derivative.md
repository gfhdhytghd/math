# T20　保留两条单份行后的导数界

取 T20 双极点，假设 $Q>5R$。用[第三份稿](third-copy.md)和[二进消去式](binary-exits.md)，可将 $p,q,Z,W,A,J,H,L$ 在实际二进单位圆上直接约化，所有端项保留。沿用原字母表示特征二 Laurent 多项式。写 $x=[H]\ge y=[L]$，实际 $W$ 份数为 $k,i$。由[二进次数界](ten-cap.md)和[辐角投影](ten-projection.md)， $y\le1+r<R$。

在 $H,L$ 中任取一组行 $I$，要求其中每条 $X$ 均从 $q+1$ 收两份，且 $[X]\le R+v_W(f(X))$。这里的 $v_W$ 沿用实际份数。则

$$
       \boxed{2R+2\lfloor h/2\rfloor+2\sum_{X\in I}[X]\le P.} \tag{1}
$$

空集也可用。特别地， $h\ge4$ 时必有 $Q\le5R$，因为 $P\le10,\ 2P<6R+1$ 给 $P-2R<4$。若 $L$ 的两份都是 QQ 且 $h\ge2$，也有 $Q\le5R$，因 $2R+2+2y\ge3R+2>P$。这两条都只在 T20 双极点使用。

## 1. 大于 P 时 G 的导数为零

记 $\partial=t\,d/dt$。反设 (1) 左边大于 $P$。由全部实际输入及 $Z^2\mid q+1$，有

$$
              Z^2 W^{2\lfloor h/2\rfloor}
                      \prod_{X\in I}X^2 \mid G=p^2+p+B .
$$

这一步用 $G=A(q+1)$，所以来自 $A$ 的 $W$ 份数也计入。左边为平方，整除 $\partial G=\partial p+\partial B$。后者支集在大小 $P$ 的中心区间内，故 $\partial p=\partial B$。

## 2. 在两个极点上检查最高项

设 $j=4R-P$，由 $5R<Q\le2P$ 和 $P<7R/2$ 知 $R<2j<3R$。令

$$
         C Z^2=1+(1+Z)J+BJ^2,\qquad Z=C^2+JD .
$$

两式的 Laurent 整性见[第三份稿](third-copy.md)，且 $C$ 支集在大小 $c=\max(j-R,6R-Q)<R$ 的中心区间内。故 $JD$ 支集在大小严格小于 $2R$ 的中心区间内。与[单极点旧稿第 6 节](../odd-perfect-e6-e10/research/e10-qq.md)同样，微分两式并用 $\partial B=\partial p$ 及 $pJ=F_5(Z)$，得

$$
        \partial C
             =J^2\partial D+(Z+C+1)^2\partial J .             \tag{2}
$$

把两极的阶分别除以 $W$ 的单端极阶。若 $\partial J$ 或 $\partial D$ 非零，则至少在一端有正极阶，因为对数参数导数没有常数项。在任一项具有正极阶的这一端，(2) 右边至少有一项的极阶超过 $c$，所以两项均非零，并且最高项抵消。

若 $j\ge R$，选 $\partial D$ 有正极阶的一端。若 $j<R$，选 $\partial J$ 有正极阶的一端。把该端 $\partial D,\partial J$ 的极阶分别记作 $d_1,j_1$，允许负数。由抵消得 $2j+d_1=2R+j_1$。又 $JD$ 的极阶小于 $2R$，所以 $D\partial J$ 的极阶严格小于 $J\partial D$ 的极阶。由 $Z=C^2+JD$，知 $\partial Z$ 在此端的极阶为

$$
                  j+d_1=2R-j+j_1>R ,
$$

最后一步分别用所选的 $d_1>0$ 或 $j_1>0$。矛盾。因此 $\partial D=\partial J=0$，继而 $\partial Z=\partial p=\partial B=0$。

## 3. 同时开平方

因为 $p$ 为平方且 $p\mid F_{11}(W)$，在其任一根处， $W$ 取十一阶本原单位根。 $F_{11}$ 可分，故 $\sqrt p\mid\partial W$。这里用重数 $2b-1\ge b$。但 $P/2>1$，故 $\partial W=0$。

对每个 $X\in I$，记 $a=v_W(f(X))$。由 $ZW^a\mid f(X)$ 及 $Z,W$ 均为平方，得 $ZW^a\mid\partial X$。若 $[X]<R+a$，则 $\partial X=0$。等号时，若非零， $\partial X$ 只能是 $ZW^a$ 的常数倍。前者只有奇指数，后者只有偶指数，同样不可能。

现在对 $p,B,Z,W,J$ 和所选各条 $X$ 同时开平方。上述整除及大小条件都保留，尤其不需要保留未选的普通行。如此无限次平分正整数跨度，矛盾。这就证明 (1)。
