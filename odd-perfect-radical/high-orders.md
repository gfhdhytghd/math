# 两条不同高次行各给一份时，行长必须互素

本篇同时适用于[三不整除时的 F2](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md)和[三整除时的两条高次来源](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/START.md)。全部结论逐个整数成立，不用 abc 或 Vojta。

设 $N$ 为奇完全数， $\operatorname{rad}(N)^2\ge N$。欧拉素数为 $q$， $p^2$ 为给 $q$ 一份的精确素数幂， $f(p)=Aq$。两条不同的高次行给 $p$ 各一份，写为

$$
  X^{n-1}\parallel N,\quad Y^{m-1}\parallel N,\qquad
  p\mid F_n(X),F_m(Y),\qquad n,m\ge5\text{ 均为奇数}.
$$

**结论。**

* $\operatorname{ord}_p X=n$， $\operatorname{ord}_p Y=m$，且 $\gcd(n,m)=1$。特别地 $nm\mid p-1$。
* 至少一条行长为素数。若 $n$ 合成且 $n\ne9$，则 $m$ 是小于 $n$ 的素数，并满足第 3 节更严格的上界。
* 若 $3\nmid N$，则两个行长均不被三整除。若 $3\mid N$ 且三整除其中一条行长，该行长只能是三的幂。达到 27 或更大时，另一条行长只能为五。

例如以下情形全部排除，包括所有输入分配和有限例外。

| 两个行长 | 排除依据 |
| --- | --- |
| 同为任一个奇数，或为 $5,25$， $7,35$ 等 | 行长互素 |
| 两个不同的合数，包括互素的 $25,49$ | 至少一个素数行长 |
| 一条行长为 15、21 或更一般的同时被三和另一种素因子整除的数 | 第 4 节，亦适用于 $3\mid N$ |
| 一条行长为 35 | 第 3 节取 $D=24$ 得另一条行长小于七，同时应与 35 互素 |

常见的 $5,7$ 与 $5,11$ 仍符合上述必要条件。

## 1. 两个小幂的乘积

由欧拉分解及反设，

$$
  M=\prod_{T\ne q}T^{a_T-2}<q\le p^2+p+1<(p+1)^2 .
$$

$M$ 是平方且不含 $p$，故 $M<p^2$。用 Ochem 与 Rao 的[定理 2](https://www.lirmm.fr/~ochem/opn/opnf.pdf#page=2)， $\sum_{T\ne q}(a_T-2)\ge52$。因此

$$
   p>3^{26},\qquad
   X^{(n-3)/2}Y^{(m-3)/2}<p.                                    \tag{1}
$$

对任一行都有 $n<p$。当 $n=5$ 显然，当 $n\ge7$ 用 $p>X^{(n-3)/2}\ge3^{(n-3)/2}>n$。因 $X\equiv1\bmod p$ 会给 $F_n(X)\equiv n\bmod p$，故 $d=\operatorname{ord}_p X>1$ 且 $d\mid n$。若 $d<n$ 则 $n\ge9$， $d\le n/3\le(n-3)/2$，于是 $p\mid X^d-1$ 且 $0<X^d-1<p$。矛盾。 $Y$ 同理。

## 2. 排除公因数

由 (1)，只要 $1\le i\le(n-3)/2,\ 1\le j\le(m-3)/2$，就有

$$
                   X^i\not\equiv Y^{\pm j}\pmod p .               \tag{2}
$$

正号时两边小于 $p$ 且素因子不同，负号时两幂乘积严格介于一与 $p$ 之间。

若 $g=\gcd(n,m)>1$，写 $n=sg,\ m=tg$。则 $X^s,Y^t$ 均为模 $p$ 的本原 $g$ 次单位根。由于有限域乘法群是循环群，调整符号后可以用一方的某个 $1\le i\le(g-1)/2$ 次幂表达另一方。

* 若 $s\ge3$，写 $X^{si}\equiv Y^{\pm t}$。有 $si\le(n-s)/2\le(n-3)/2$。又 $t=m/g\le(m-3)/2$，当 $m=5$ 时直接用 $t=1$，当 $m=7$ 同理，其余用 $m\ge9$。矛盾。 $t\ge3$ 时交换两行。
* 故只剩 $n=m=g$。若 $g\ge7$，只能 $i=(g-1)/2$。将 $X^i\equiv Y^{\pm1}$ 平方便得 $X\equiv Y^{\pm2}$，仍违反 (2)。
* 若 $g=5$，取 $X<Y$。除这两条高次行外还剩指数减二之和至少 48，故 $3^{24}XY<p$。由 $X^2<p$ 及 (2) 排除 $X^{\pm1}\equiv Y$ 和 $X^2\equiv Y$，只能 $Y^2\equiv X$。但这给出

$$
            F_5(Y)\equiv X^2+X+1+Y(X+1)\pmod p,
$$

右边介于零和 $3XY$ 之间，再次矛盾。因此两个行长互素。

## 3. 若行长为合数

令 $n$ 为合数， $s$ 是它的最小素因子， $h=n/s$。由阶为 $n$， $p\mid F_s(X^h)$。若 $n$ 还有一个不同的素因子 $r$，则 $F_s(X^{h/r})$ 整除 $F_s(X^h)$，却不含 $p$。前一个整除是因为将 $s$ 次本原单位根取 $r$ 次幂仍为 $s$ 次本原单位根，也可直接用 $1+Z^r+\cdots+Z^{(s-1)r}$ 模 $F_s(Z)$ 的余数。定义

$$
 D=
 \begin{cases}
 n-h & \text{总是可用},\\
 (s-1)(h-h/r) & \text{若有另一素因子 }r .
 \end{cases}
$$

第一种有 $p<X^D/(1-X^{-h})$。第二种有 $p<X^D$，因为 $F_s(X^h)/X^{(s-1)h}<F_s(X^{h/r})/X^{(s-1)h/r}$。

除 $n=9$ 外， $c=n-3-D$ 是至少为二的偶数。令 $T=X^{c/2}$，总有

$$
      p<X^D/(1-1/T^2),\qquad
      Y>T,\qquad                 m-1<\frac{2D}{n-3-D}.            \tag{3}
$$

第一式在第一种取法下用 $c=h-3$。为证第二式，用 (1) 及 $p\le F_m(Y)<Y^{m-1}/(1-1/Y)$。得到

$$
    T^2 X^D Y^{m-3}<p^2<
        \frac{X^D Y^{m-1}}{(1-1/T^2)(1-1/Y)}.
$$

所以 $T^2-1<Y^3/(Y-1)=Y^2+Y+1+1/(Y-1)$，排除 $Y<T$。相等亦违反素因子不同。因 $Y\ge T+1$、 $m-3\ge2$，有

$$
     T^{m-3}\le Y^{m-3}(T/(T+1))^2
       < Y^{m-3}(1-1/T^2)^2<X^{2D-(n-3)} .
$$

代入 $T=X^{c/2}$ 即得 (3)。若 $n$ 合成且 $n\ne9$，(3) 也给 $m<n$，最宽时 $c=2,\ D=n-5$。

最后，两条行长不可能同时合成。否则由互素性至少一条不等于九，设为 $n$。上面已得 $Y>T\ge X$。若 $m\ne9$，交换两行即矛盾。若 $m=9$，则 $p\le F_3(Y^3)<Y^6/(1-Y^{-3})$。把它与 $p<X^D/(1-1/T^2)$ 相乘，(1) 给 $T^2<(1-Y^{-3})^{-1}(1-1/T^2)^{-1}<2$，亦不可能。

## 4. 三的限制

当 $3\nmid N$，平方底数 $p\equiv-1\bmod3$，故 $3\nmid p-1$。当 $3\mid N$，若 $3\mid n$ 且还有另一素因子，取 $s=3$ 和第二种 $D=2h-2h/r$，有 $2D\le4(n-3-D)$。这与 (3) 及 $m\ge5$ 矛盾。若 $n=3^k\ge27$，取第一种 $D=2h$，则 $m-1<4h/(h-3)\le6$，只能 $m=5$。行长九不受这个数值上界约束。

[局部不等式与五次恒等式](lean/HighOrders.lean) · [F2 的有效上界算法](effective-pair.md)
