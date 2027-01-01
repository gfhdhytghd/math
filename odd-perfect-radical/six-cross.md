# 六次　S0b 的双极点也只有单份

采用[六次的分组和输入](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/OPEN_CASES.md)及[六次单份稿](six-simple.md)的共同假设。S0b 是 $\nu=0,\ \lambda=1,2,3$。本文在三个数值上同时证明

$$
    R>1,\qquad r<\min(2,R),\qquad
    K_Z\le2 .
$$

在双极点下，任一普通行给 $Z,W$ 的份数分别至多为一，且

$$
              m_Z\le3,\qquad g+K_Z\ge1.                       \tag{1}
$$

特别地，S0b 双极点的 $g=K_Z=0$ 子族全部排除。这里允许两列有相同的外部供给者。结论不涉及单个整数，也没有排除 $g+K_Z>0$ 的全部分配。

## 1. 费用

由 $2R+4+\gamma\le2P,\ P+\lambda\le4R,\ P\le6$ 以及共同零点上界，得到

$$
     0<\gamma\le\min(6R-4-2\lambda,8-2R,
                         \max(4R-3-\lambda,4-R-\lambda)).
$$

第一项给出 $R>1$。若 $1<R<2$，有 $4R-4<2R,\ 3-R<2R$。若 $R>2$，有 $8-2R<4$。在 $R=2$ 处用[六次单份稿式 (3)](six-simple.md)的严格号得 $2P+\lambda<13$，故 $\gamma<4$。这样 $\gamma<2\min(2,R)$，给出 $r$ 的结论。按 $Z$ 归一时另一主列大小 $1/R>1/3$。若 $K_Z\ge3$，同文第 2 节给出 $\gamma\ge2R$，矛盾。

## 2. 双极点供份

由 $W\mid F_5(Z)$，两列在三处没有共同的约化根。按[单份与重复份第 3 节](simple-shares.md)，重复给 $Z$ 要求 $r\ge2R$，重复给 $W$ 要求 $r\ge2$。两种都不可能。

因此 $m_Z$ 就是给 $Z$ 的普通行数。其中至多一条大小不超过 $r$，因为 $r<R$，而任意两条的较大者至少为 $R$。其余各行中，若有三条，按 $Z,W$ 两列的带符号赋值投影。每条都是纯 $Z$ 或混合行。两条同类共线的行会有相等的正辐角，违反底数互异。三条都不共线时只能是一条纯 $Z$ 与两条符号不同的混合行，三项关系系数的绝对值是 $2,1,1$，由[辐角的整数递降](../odd-perfect-e6-e10/research/e6-spacing.md)排除。这里的投影只对大小严格超过 $r$ 的行使用，理由见[两列投影第 2 节](../odd-perfect-e6-e10/research/e10-angles.md)。这给 $m_Z\le3$，由 $m_Z=4-g-K_Z$ 即得 (1)。

若 $m_Z=3$，则必有一条大小在 $[R/2,r]$ 的行，因此 $\gamma\ge R$。另外两条中至少有一条混合行。若 $r<1$，还可照[六次单份稿第 3 节](six-simple.md)得到 $m_W\le3$，且合计至多两条普通行大小超过 $r$。
