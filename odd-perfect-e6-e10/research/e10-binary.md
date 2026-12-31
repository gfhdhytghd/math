# 二进约化中排除 $q$ 范数大

本篇加强[双收稿第 3 节](e10-qq.md)。不限制 $H$ 的来源。引理见 [Lean 证明](lean/Binary.lean)中的 `no_large_q`。

**引理。** 在任意特征二域上，不存在非常数多项式 $p,Z$ 同时满足

$$
                 p\mid F_5(Z),\qquad Z^2\mid f(p),\qquad f(X)=X^2+X+1. \tag{1}
$$

**两个商。** 设 $m=\deg p,\ S=\deg Z,\ pJ=F_5(Z),\ Z^2K=f(p)$。有 $S\le m\le4S$ 及 $(p,Z)=1$。由 $(1+Z)F_5(Z)=1+Z^5$，有 $Z^2(K+Z^3)=p(p+1+(1+Z)J)$，故有多项式 $L$ 使

$$
                   K=pL+Z^3,\qquad Z^2L=p+1+(1+Z)J .           \tag{2}
$$

**两个导数。** 先反设 $p'\ne0$。记 $U=K',\ V=L',\ D=LU+Z'$。求导给

$$
 \begin{gathered}
                 p'=Z^2U,\qquad U=pV+Z^2 D,\\
                 Z^2(U+V)=((1+Z)J)' .                          \tag{3}
 \end{gathered}
$$

所以 $U\ne0,\ 2S+\deg U<m$。若 $\deg J\le S$，则 (3) 最后一式右侧次数小于 $2S$，只能 $U=V$。这时 $Z^2\mid(p+1)U$，而 $(p+1,Z)=1$，故 $Z^2\mid U$，违反 $m\le4S$。于是

$$
            S<\deg J<2S,\quad 2S<m<3S,\quad \deg U,\deg V<S .
$$

最后用到 $\deg((1+Z)J)<3S$ 和 (3)。零多项式的次数视为负无穷。

**保留 $Z^4$ 的余式。** 用 (2)(3) 写出 $KV+D=Z'+Z^2(LD+ZV)$。因此

$$
 \begin{aligned}
 U^2+UV+V^2
   &= f(p)V^2+Z^2DV+Z^4 D^2\\
   &= Z^2 Z'V+Z^4\big(D^2+(LD+ZV)V\big).
 \end{aligned}                                                 \tag{4}
$$

左侧次数小于 $2S$，故为零。由 $U\ne0$ 得 $V\ne0$。再把右侧除以 $Z^2$，得 $Z^2\mid Z'V$，次数比较迫使 $Z'=0$。对 $pJ=F_5(Z)$ 求导，得 $p\mid p'J$，于是 $p\mid UJ$。但 $UJ\ne0$ 且 $\deg(UJ)<m-2S+4S-m=2S<m$，矛盾。

**递降。** 故 $p'=0$。对 $(1+Z)pJ=1+Z^5$ 求导，得 $p\mid Z^4Z'$。由互素性和 $m\ge S$ 得 $Z'=0$。继而 $J'=K'=0$。四个多项式都是参数平方的多项式。换一次变量仍有 (1)，而 $S$ 减半。这样正整数 $S$ 可以无限递降，不可能。

**分盘上的用法。** 取[双收稿第 2 节](e10-qq.md)的二进原盘。若 $q$ 大，则 $p$ 单位， $\|A\|<1$， $G$ 约化为 $f(p)$。 $Z$ 大时 $p\mid Z^4$ 与 $Z^2\mid f(p)$ 矛盾。 $Z$ 单位时违反 (1)。故每盘 $q$ 都是单位。
