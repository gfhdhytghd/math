# T11 的两条单份都要求 Z 不整除 A

在十次上段的 T11、T10 中， $g=1$。本篇对 $Z\mid A$ 的子分支使用[共同曲线](common-curve.md)的入口、[实际供给者下界](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/PREREQUISITES.md)和[两列投影](ten-projection.md)。单极点和双极点均适用。

* T11 的两条单份分配全部满足 $Z\nmid A$，所以 $Z\mid q+1$。
* T10 中，三条单份或一条三份均满足 $Z\nmid A$。
* T11 的单条双份若 $Z\mid A$，则外部付款行 $T^a$ 必为四次或六次，且 $U\le5$。下文另给六次的限制。

## 1. 当 Z 整除 A 时的费用

反设 $Z\mid A$。则 $R\le\omega$，所以

$$
       3R+8+\gamma\le 2P\le \min(6R+1,20),\qquad
       2r\le\gamma\le\min(3R-7,12-3R)\le 5/2.                 \tag{1}
$$

特别地， $\gamma<R$ 且 $r<R-1$。前者将两段分别用于 $R\le19/6$ 和 $R\ge19/6$，后者由 $3R-7<2R-2$ 在 $R<5$ 时成立。三条单份要求 $R/2\le r$，单条三份要求 $R-1\le r$，故 T10 的这两个拆分已经排除。

## 2. T11 的较小一行

在 T11 中，实际外部付款行给出

$$
            \gamma\ge R/2+7/20.
$$

四次行使用加入该行后的下界，更高次行本身花费至少 $2R/3$，因 $R>11/5$ 已足够。由 (1) 得

$$
         \frac{147}{50}\le R\le\frac{233}{70},
         \qquad P>3R .                                         \tag{2}
$$

事实上若 $P\le3R$，便有 $3R\ge8+\gamma\ge R/2+167/20$，从而 $R\ge167/50>233/70$。

取 $j=[J]=4R-P$，则 $R-1/2\le j<R$。若是两条单份，较小行 $L$ 由[两列投影](ten-projection.md)第 4 节满足

$$
                y=[L]\le1+r\le9/4<R-1/2\le j .
$$

另因 $Z\mid f(p)$ 和 $pJ\equiv1\bmod Z$，有 $Z\mid f(J)$。但 $Z\mid f(L)$，所以 $Z$ 整除 $J-L$ 或 $J+L+1$。两者最终为正且小于 $Z$，矛盾。这里仅有一份 $Z$ 在 $G$ 中，没有用到[两份的余式](t20-source.md)。

## 3. T11 的单行双份

令 $T^a$ 给 $Z$ 一份， $t=[T]$。由[外部行的乘法阶](third-order.md)， $a$ 有界且不等于八。若 $a\ge10$，则 $\gamma\ge(a-2)t\ge4R/5$。但 (1) 给 $\gamma/R\le15/19<4/5$。故只剩 $a=4,6$。

扣掉此行后，令 $r'=r-t$，则

$$
        2r'\le\gamma-(a-2)t\le\gamma-R/2\le 11/12<1.
$$

最后一步将 (1) 的两段在 $R=19/6$ 处分开比较。每条只给 $W$ 的普通行大小均至少为 $1/2>r'$。以 $W,T$ 作[两列投影](../odd-perfect-e6-e10/research/e10-angles.md)，这样的行至多两条。因 $r\le5/4<2$，每条至多给三份，三份行至多一条。所以 $U\le5$。

若 $a=6$，还有 $2r\le\gamma-2t\le\gamma-R/3$，故 $r\le13/18<1$。普通行大小不超过 $1+r<2$，只能给一份或两份，给两份的至多一条。故 $U\le3$。同时给 $Z$ 双份的行大小满足 $R+(k-1)_+\le x\le R+1+r$，故 $k\le2$。
