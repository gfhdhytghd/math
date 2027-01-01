# 两条单份中，有一条从 J 收份时的整数余式

此处只要求 $pJ=F_5(Z)$， $G=p^2+p+B$， $B=1+A\ge2$， $Z\mid G$。设两条不同的普通平方行 $H,L$ 各给 $Z$ 一份，且 $H\mid J$。记 $x=[H], y=[L]$，前两节不对两者排序。采用[共同入口](common-curve.md)的 $P,Q,R$，所以 $[J]=4R-P,\ [B]=2P-Q$。结论适用于 T20、T11 的两条单份，也可用于其他满足同一条件的分配。

**必要条件。** 下列两式至少有一式成立，

$$
                     Q\le7R-2x,\qquad y\ge P+x-3R .             \tag{1}
$$

另有 $2Q\le15R-4x$。第一式和第二式的选取不依赖两个根模 $Z$ 的符号。

## 1. 只用整数整除

令 $D=J/H$。由 $pJ\equiv1\bmod Z$ 及 $Z\mid G$ 得 $Z\mid1+J+BJ^2$。乘 $H$ 并用 $H^2\equiv-H-1,\ H^3\equiv1\bmod Z$，有

$$
                 Z\mid BD^2-D-(D-1)H .
$$

因 $Z$ 为素数且 $Z\mid f(H), f(L)$，可取 $v=L$ 或 $v=-1-L$ 使 $H\equiv v\bmod Z$。于是

$$
              Z\mid E,\qquad
              E=BD^2-D-(D-1)v=AD^2+(D-1)(D-v).               \tag{2}
$$

$E$ 必非零。若 $D=1$，则 $E=A>0$。若 $v<0$，后一式为正。余下 $v=L,\ D>1$。若 $E=0$，对 $D$ 取模有 $D\mid L$，所以 $D=L$，又得 $E=AD^2>0$，矛盾。

不选取 $v$ 时，令 $a=BD^2-D,\ b=D-1$。从 $a\equiv bH\bmod Z$ 也有

$$
                    Z\mid a^2+ab+b^2 .
$$

此数为正，因为 $a>0,\ b\ge0$。

## 2. 两个大小界

写 $d=4R-P-x=[D]$。由 (2) 和 $|E|\ge Z$，

$$
       R\le\max(2P-Q+2d,d+y)
                       =\max(8R-Q-2x,4R-P-x+y),
$$

正是 (1)。由正整数 $a^2+ab+b^2\ge Z$ 同理得 $R\le2(8R-Q-2x)$，即另一界。

以下额外假定 $x\ge y$。若 $Q>5R$，由于 $x\ge R$，只能有 $y\ge P+x-3R\ge P-2R$。又 $y\le r+1$， $2R+8+2r\le Q$，因此 $2P-Q\le2R-6$。若 $H,L$ 都不给 $W$，改用 $y\le r$，得到 $2P-Q\le2R-8$。但 $Q>5R$ 和 $P\le10$ 使 $R<4$，所以后一情形必有 $Q\le5R$。这里使用了[两列投影](ten-projection.md)对 $y$ 的界。
