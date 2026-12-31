# 六次端点 · 只用整数 abc 的正间距

**结论。** 设 $N$ 沿无穷子列为奇完全数， $3\nmid N,\ \operatorname{rad}(N)^2\ge N$。采用[原问题](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/5d6a418b321eae0690c1b947f3ef89780df9434c/README.md)的四个不同素数 $p^2,Z^4,W^6,q$、指定整除和 $\nu=1,\ g=0,\ h=3$。若 $W\to\infty,\ R=17/15$，且有一条平方行 $H^2$ 给 $Z$ 一份、给 $W$ 三份，则只用整数 abc 就有

$$
               \boxed{v\le1809/1600=R-13/4800<R}.
$$

不使用截断 Vojta、曲线归约或 $Q\ge2R+5$。若接受后一个下界，[端点短证](issue-1.md)中整数 abc 的部分给更强的 $v\le49/45$。这里的目的在于去掉这个下界。只问 $v<R$ 时，可在第 1 节得到 $\delta\ge0$ 后一直取 $\delta=0$。

## 1. 保留 $A$ 的根基

**本篇单独换尺度。** 置 $B_0=W^{1/30}$，以 $\langle X\rangle=\lim\log X/\log B_0$ 计大小，故 $\langle W\rangle=30,\ \langle Z\rangle=34$。用 $`O_*(b)`$ 表示绝对值至多为 $B_0^{b+o(1)}$。取子列固定所需份数与极限。写

$$
 \begin{gathered}
 f(U)=U^2+U+1,\qquad pJ=F_5(Z),\quad pZV=F_7(W),\\
 Aq=f(p),\qquad G=A(q+1),\qquad ZW^3\mid f(H).
 \end{gathered}
$$

记 $\Gamma=2r+E$ 为[外部高次行](e6-core.md)在新尺度的总费用。即 $r$ 是这些底数乘积的大小， $E$ 是各行 $T^a$ 所贡献的 $(a-4)\log T/\log B_0$ 之和的极限。根基反设给

$$
        188+\Gamma\le\langle q\rangle
         =2\langle p\rangle-\langle A\rangle .
$$

反设 $v>R-13/4800$。若 $W\mid A$ 或 $H$ 收外部一份，由[上段稿第 1.1 节](e6.md)的初等分母估计，已有 $v\le87/80$，矛盾。由 $\langle H\rangle\ge62$ 及 $\langle p\rangle\ge94$， $J,V$ 也都给不了 $H$。所以

$$
 \begin{gathered}
 W^3H^2\mid q+1,\quad \langle p\rangle=112+\delta,\quad
 \langle q\rangle=214+\epsilon,\quad \langle H\rangle=62+\eta,\\
 \delta=30(R-v)<13/160,\qquad \epsilon\ge2\eta\ge0 .
 \end{gathered}
$$

记 $\alpha=\langle\operatorname{rad}(A)\rangle$。对 $4G=(2p+1)^2+(4A+3)$ 除去两加数的公因数 $d$ 后用整数 abc。和的根基至多为

$$
                 2\operatorname{rad}(A)\, W H\,
                       \frac{q+1}{W^3H^2}.
$$

两加数的根基至多为 $2p+1$ 和 $(4A+3)/d$。约去 $d$ 和大小为 $\langle A\rangle$ 的因子，得

$$
        122+\eta=60+\langle H\rangle
        \le \langle p\rangle+\alpha,\qquad
        10+\eta-\delta\le\alpha\le10+2\delta-\epsilon .
$$

因此 $\epsilon+\eta\le3\delta$，特别 $\delta\ge0$。 $A$ 的因子全是外部高次底数，因为 $g=0,\ W\nmid A$，且 $p,q$ 的份数收满，平方行之间不供份。故

$$
 \begin{gathered}
  \Gamma\le26+\epsilon<4199/160<105/4,\quad
  r\le\Gamma/2<105/8,\quad r\ge\alpha>9,\quad E<33/4,\\
  \langle J\rangle=24-\delta,\quad
  \langle V\rangle=34-\delta,\qquad
  \left\langle(q+1)/(W^3H^2)\right\rangle<1/4 .                \tag{1}
 \end{gathered}
$$

## 2. 恰有一条同伴

$W$ 已收满。 $Z$ 从 $F_7(W)$ 和 $f(H)$ 各收一份，还缺两份。所有给 $Z$ 的其他平方行都只给这一个主列，底数大小至少 $17>r$。由[纯行间距第 3 节](e6-spacing.md)，至多一条。这里每条至多给两份。若全由外部承担，按[分母估计第 2 节](e6-core.md)要付至少 $7\cdot34/6>\Gamma$。故恰有一条同伴 $X^2$。记 $x=\langle X\rangle$。由 (1)，它不能收 $q+1$。

* 若为 $20$ 行，则 $x\ge34$。它不收 $J$，外部付不起两份，所以必须从 $V$ 和外部各收一份。故 $x=34,\ \delta=0$。
* 若为 $10$ 行，则外部须给 $Z$ 一份。它不能再给 $X$ 一份。否则两份总大小至少 $51$，若有至少六次或无界的供给者，要付至少 $51/2+17/6$。若全为四次，纳入实际的一条或两条供给者及给它们的全部平方行后，最小大小至少 $17/8$，还须付至少 $17/16$，也超出 (1)。故 $X$ 收 $JV$ 或 $VV$，两份 $J$ 因 $2x>24$ 不可能。

在 $JV$ 情形，置 $C=f(X)/Z$，则 $ZC\equiv1\bmod X$。由 $X\mid F_5(Z)$ 得 $X\mid F_5(C)$，所以 $x\le4(2x-34)$，即 $x\ge136/7$。在 $VV$ 情形， $2x\le34-\delta$ 强制 $x=17,\ \delta=0$。

在三种情形中，取旧核心为 $p,q,W,Z,H,X$ 六条行。其丰度积 $\Pi$ 的最简分母都是单个素数 $L$，大小为 $34$。 $20$ 时是 $X$，其余是 $Z$。这是因为核心外只欠上述一份输入，且全体供份精确。给这一份的外部行必为四次 $T^4$，否则 $E\ge34/3$，违反 (1)。记 $t=\langle T\rangle\ge17/2$。 $T$ 还必须整除 $A$，否则 $\alpha\le r-t<5$。于是

$$
                  17/2\le t\le10+2\delta-\epsilon<41/4 .        \tag{2}
$$

## 3. $20$ 和 $JV$ 都不合

这两种情形下旧核心最小大小 $b_0\ge136/7>25t/14$。把 $T$ 及给 $T$ 的所有新平方行纳入。由[分母估计第 3 节](e6-core.md)和 (1)(2)，

$$
     \Gamma\ge14t/5,\qquad t<75/8,\qquad
     \rho=\Gamma-2t<87t/80 .                                    \tag{3}
$$

最后一式用 $4199/160=(2+87/80)(17/2)$。因 $L\mid F_5(T)$，只加入 $T$ 时丰度积 $\Pi F_5(T)/T^4$ 的分母只可能是 $T$ 的幂。又 $T\mid A$，故旧核心已给 $T$ 至少一份。若旧核心给了 $4-m$ 份， $0\le m\le3$，则

$$
                  T^m\Pi F_5(T)/T^4
$$

为整数。当 $mt<b_0$ 时，它严格大于 $T^m+\cdots+1$，又只相差 $o(1)$，不可能。 $20$ 时 $b_0=30>3t$，已经矛盾。 $JV$ 时 $b_0>2t$，故 $m=3$。

**至少两份由新平方行给出。** 若还有两份由其他高次行给出，则 $\rho\ge7t/6$，违反 (3)。给 $T$ 的新平方行 $Y^2$ 只给 $T$ 与其余外部列，因旧核心已收满。用整数 abc 于 $Y^3=1+(Y-1)f(Y)$，若给 $T$ 共 $j$ 份，有

$$
        (j-1)t\le\langle Y\rangle\le t+(r-t)
                        \le t+\rho/2< (1+87/160)t .
$$

故 $j\le2$。左边用 $f(Y)$ 中 $T$ 的重复份数，右边用余项的根基大小至多 $r-t$。任意两条这种行中，较小者至多 $r-t\le\rho/2$，由[纯行间距第 3 节](e6-spacing.md)。同时至多一条小于 $t$，因为两底数之差或和加一被 $T$ 整除。所以至多两条。若给两份的行还有同伴，则同伴小于 $2t/3$，由同文第 2 节取 $n=3$，两份行大小至少 $2t$，矛盾。由此新平方行恰给两份，且至少有一条 $Y$ 的大小不小于 $t$。

**这条 $Y$ 的两份输入。** 其他高次行还要给 $T$ 一份，不能再给 $Y$ 一份。否则若有一份由至少六次行或无界行给出，须付至少 $7t/6$。若都由四次行给出，把这些供给者和相应平方行加入当前核心。所有底数都至少为 $t/8$。由[分母估计第 4 节](e6-core.md)条件一取 $d=t/8$，还须付 $7t/80$。加上两份的费用至少是 $87t/80$，违反 (3)。

于是两份只能来自旧核心和 $T$。平方行不能给 $Y$。 $q+1$ 的余项小于 $1/4$，另有

$$
        \langle J/X\rangle\le24-136/7<t,\qquad
        \langle F_5(T)/Z\rangle=4t-34<t .
$$

只剩 $V/X$，但 $\langle V/X\rangle\le34-136/7<2t$，给不了两份。排除了 $JV$。

## 4. $VV$ 的两个整数余式

只余 $x=17,\ \delta=0$，故 $\epsilon=\eta=0$。设

$$
          C=f(X)/Z,\qquad D=f(H)/(ZW^3).
$$

两者都是正整数，大小均为零。下面只用 $\langle X\rangle=17,\ \langle W\rangle=30,\ \langle Z\rangle=34,\ \langle H\rangle=62,\ \langle p\rangle=112,\ \langle q\rangle=214$ 和 **$Z\Pi$ 是整数**。尤其无须把 $C,D$ 当成有界常数。

**第一步。** 置

$$
 \begin{gathered}
   M=C Z\Pi=f(X)\Pi,\qquad a=C+2,\qquad b=C^2+C+1,\\
   P_0=X^2+2X+3+C,\qquad d=M-P_0,\qquad K=dW-M .
 \end{gathered}
$$

这些量都是整数。写 $h_U=\sigma(U^{a_U})/U^{a_U}$，其中 $a_U$ 是实际指数。先对 $X,Z$ 合并。由 $Z=f(X)/C$，有

$$
     f(X)h_Xh_Z=P_0+\frac{a}{X}+\frac{b}{X^2}
                    +\frac{C^3}{X^2 f(X)}+\frac{C^4}{X^2 f(X)^2}.
$$

乘上其余四个丰度，再乘 $(W-1)/W$。由 $h_W(W-1)/W=1-W^{-7}$，可得

$$
 \frac{M(W-1)}W=P_0+\frac a X+\frac b {X^2}
                         +\frac{X^2}H+O_*(-45).                \tag{4}
$$

保留的 $X^2/H$ 来自 $h_H$。误差中 $X/H$ 的大小是 $-45$，上式前两条行留下的尾项为 $`O_*(-68)`$， $p,q$ 的误差最多是 $`O_*(34-112)`$。

因此 $`K=a W/X+b W/X^2+W X^2/H+O_*(-15)`$，给出 $\langle K\rangle=13$。又 $`dW=M+K=X^2+2X+O_*(13)`$，故 $d$ 最终为正， $\langle d\rangle=4$。

**第二步。** 令 $L_0=dK-aX-2a-b$。把 $dW=X^2+2X+3+C+d+K$ 代入上一段的 $dK$，逐项得

$$
              L_0=\frac{X^4}{H}+\frac{aK}{X}+O_*(-11).
$$

三处误差分别来自 $`d\,O_*(-15)`$，取出 $aK/X$ 后的 $`O_* (4-17)`$ 及 $`O_*(-17)`$，以及把 $dW$ 换成 $X^2$ 时的 $`O_*(51-62)`$。故 $\langle L_0\rangle=6$。再用 $`dK=aX+O_*(6)`$，有 $`K/X=a/d+O_*(-15)`$，所以

$$
           L_0=\frac{X^4}{H}+\frac{a^2}{d}+O_*(-11).           \tag{5}
$$

由 $`dW=X^2(1+O_*(-17))`$ 以及 $`CH^2=D X^2 W^3(1+O_*(-17))`$，得

$$
             D\frac{X^8}{H^2}=C d^3+O_*(-5).                   \tag{6}
$$

**第三步。** 令 $S=D L_0^2-C d^3$。由 (5)(6) 得 $`S=O_*(2)`$，且

$$
     D(dL_0-a^2)^2-C d^5-Da^4
        =d(dS-2Da^2L_0)=O_*(3).
$$

这里 $3=2\cdot4+6-11$，也等于 $2\cdot4-5$。左边是 $d$ 的整数倍，而 $d$ 的大小为四，所以

$$
                    d S=2Da^2L_0 .
$$

平方后用 $D L_0^2=S+C d^3$ 消去 $L_0^2$，得到

$$
               d^2(S^2-4CDa^4d)=4Da^4 S .
$$

右侧为 $`O_*(2)`$，左侧是大小为八的 $d^2$ 的整数倍，只能同为零。于是 $S=0$，由前一等式 $L_0=0$，违反 $C d^3>0$。至此三种同伴全部排除，证明了开头的间距。

**复核。** [Lean 极限证明](lean/AbundanceLimit.lean)从六个大小、 $C,D$ 的大小上界、 $f(X)=CZ,\ f(H)=DZW^3$ 以及下面的整数等式出发，

$$
 M X^2 Z^2 W^6 H^2 p^2 q=C^2 F_5(Z)F_7(W) f(H)f(p)(q+1).
$$

这就是 $M=CZ\Pi$ 清去分母。证明使用[整数数列的大小](lean/Growth.lean)核验 (4) 至 (6) 所需的误差以及两个严格比较，再用[整数证明](lean/Abundance.lean)得到矛盾。前面三节使用的整数 abc、份数和有限核心仍由正文给出，[复算器](abc_endpoint.py)检查相应的有理数比较。
