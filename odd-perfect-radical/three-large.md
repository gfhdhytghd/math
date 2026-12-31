# 方向 A　允许任意有向环的主指数界

采用[共同题设](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/START.md)及[两端根基很小的路径引理](sparse-path.md)。本篇使用截断 Vojta 定理 A 和整数 abc。下界、上界及序列极限都针对假设违反根基界的奇完全数。

**结论一。** 给定任意整数 $m\ge0$，所有 $|Y|\le m$ 的反例有共同的主指数上界 $a\le C(m)$。这里 $Y$ 是模三余一的平方行底数集合。对 $Y$ 内的边及环不作限制。特别地，任意固定的 $v_3(N)$ 上界都给出一个主指数上界。

**结论二。** 设 $a\to\infty$。从欧拉行直接收到至少一份的 $Y$ 中顶点出发，沿 $Y$ 中的边走至多固定的 $k$ 步。所有这样能到达的顶点，每一个给 $p$ 的份数都是 $o(a)$，误差对顶点一致。若某行给出至少 $\epsilon a$ 份， $\epsilon>0$ 固定，则在这个子列上，对任意固定整数 $k$，最终必有至少 $k$ 个互异的 $y\in Y$ 满足

$$
             y>q^{\epsilon/3},\qquad y\nmid q+1 .
$$

特别地， $\log N/\log q\to\infty$。这里说的是一条行给出固定比例的份数。不能从逐行 $o(a)$ 直接推出所有行合计为 $o(a)$。

## 1. 约数和与大小

沿用 $F_j(X)=1+\cdots+X^{j-1}$， $f=F_3$。设 $q$ 是欧拉素数， $p$ 是给它一份的唯一底数， $a=v_p(N)$， $A=F_{a+1}(p)/q$， $B=(q+1)/2$。由题设的共同归约， $v_q(N)=1$ 且

$$
 M=\prod_{\substack{r\ne p,q\\ a_r\ge4}}r^{a_r-2},
 \qquad AM< p^3/(p-1),\qquad
 p^{a-2}<q<2p^a .
$$

反设 $a\to\infty$，于是 $L=\log q\sim a\log p$。记 $H$ 为 $p,q$ 以外的高次行集合， $S_H$ 为这些行的输出之积。因 $a_r\le 2(a_r-2)$，有 $S_H\le2M^2$。所以 $\log(p A S_H)=o(L)$。这包括 $p=3$ 的可能。

为使证明自足，写出[上游命题二](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_three.md#4当-a-无界时哪些顶点承担主要供给)所用的根基估计。置

$$
       B_0=p^{a+1},\qquad T=A(p-1)-1>0,\qquad
       B_0+T=2A(p-1)B.
$$

除以左侧两项的最大公因数，其对数至多 $\log T=o(L)$。对互素三元组用[整数 abc](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L119-L138)，先固定误差再让它趋于零。除 $\operatorname{rad} B$ 外其余根基对数合计为 $o(L)$。得

$$
                 \log(B/\operatorname{rad} B)=o(L).
$$

令 $X$ 是模三余二的平方行底数集合。因为 $f$ 的素因子只能是三或模三余一的素数， $\prod_{x\in X}x^2\mid ABS_H$。其中 $v_x(B)\ge2$ 的 $x$ 的乘积整除 $B/\operatorname{rad} B$，余者的乘积整除 $AS_H$。因此

$$
                       \log\prod_{x\in X} f(x)=o(L).
$$

这是因为这些行的丰度积至多是二。可能单列的 $3^2$ 只给出 $13$。又 $p\nmid 2A(p-1)$， $v_p(B)\le a$，故由 $B_0+T$ 的等式有 $p^{v_p(B)}\mid T$。按 $p$ 列的守恒得

$$
        b_y=v_p(f(y)),\qquad \sum_{y\in Y} b_y=a-o(a).           \tag{1}
$$

## 2. 固定长度的路径不能输送一大份

把 $Y$ 内的边定义为 $u\to v$ 当且仅当 $v\mid f(u)$。若 $Y$ 非空，最大底数 $z$ 必从 $Y$ 外收到至少一份。否则同源两份要求 $3z^2\le f(u)$ 且 $u<z$，不可能。若 $u,v<z$ 各给一份，则 $z\mid(u-v)(u+v+1)$。两个因子都被三整除，均非零且绝对值小于 $3z$，也不可能。因此由第 1 节各个外部来源有 $\log z\le L+o(L)$。

固定 $k$。若结论二的第一句不成立，取子列和固定长度的路径

$$
            X_1\mid B,\qquad X_{i+1}\mid f(X_i)\ (1\le i<d),
           \qquad D=p^{b_{X_d}}\mid f(X_d),
           \qquad d\le k+1,\quad b_{X_d}\ge\epsilon a .
$$

这里 $X_i$ 是路径中的 $Y$ 顶点。 $B_0,D$ 的对数都与 $L$ 同阶，二者乘积的根基为 $p$， $T$ 的高度为 $o(L)$。中间各数的高度为 $O(L)$，首步用 $X_1\mid B_0+T$。所有多项式 $f$ 均无有理根。这与[路径引理](sparse-path.md)矛盾。取极大值的顶点也可这样取子列，故估计一致。

## 3. 追溯两份输入

若 $b_{y_0}\ge\epsilon a$，则由 $p^{b_{y_0}}\le f(y_0)$ 知 $y_0>q^{\epsilon/3}$。对固定 $k$，第 2 节排除了距离 $y_0$ 至多 $k$ 步的任何上游顶点直接收到 $B$。高度超过 $(\epsilon/3)L$ 的顶点也收不到 $Y$ 以外其余各行的输入，第 1 节已说明从 $p$ 行要先去掉给 $q$ 的那一份。

现在从 $y_0$ 开始，每次取两份 $Y$ 内输入中较大的来源。由第 2 节关于两份输入的同一论证，它严格大于当前顶点。这一选择可以重复 $k$ 次，选出的顶点互异、均大于 $q^{\epsilon/3}$，也均不整除 $q+1$。从而 $\log N/\log q\ge2k\epsilon/3$ 对每个固定 $k$ 最终成立。

若 $|Y|\le m$，则 $m=0$ 时 (1) 已矛盾。 $m>0$ 时 (1) 给出某个 $b_y\ge a/(2m)$，取 $k=m+1$ 即矛盾。最后因 $|Y|\le v_3(N)$，结论一成立。

## 4. 量词

[上游的命题一](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_three.md)在 $|Y|\le2$ 或没有内部箭头时，另有 $a\ge14$ 的有限性结论。本篇放开了固定行数下的环和箭头限制，但没有指定 $C(m)$ 的数值。它没有把所有 $m$ 的上界取成同一个数，也没有断言 $a$ 有界时 $N$ 有界。
