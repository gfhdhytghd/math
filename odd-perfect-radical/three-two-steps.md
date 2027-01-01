# 方向 B　互供对的两步高次来源只可能来自四次或六次

在[互供](three-mutual.md)及[最大底数稿](three-maximum.md)的全部条件下，采用题设的截断 Vojta 定理 A。设 $P,S$ 是互供对 $p,s$ 的任意一种排列。另取 $Y$ 中的一条平方行 $y$ 向 $P$ 供份。考虑实际路径

$$
         H^e\parallel N,\qquad e\ge4,\qquad
             y\mid F_{e+1}(H),\qquad P\mid f(y),\qquad y\ne S .
$$

**定理。** 在这样的无穷反例子列上，最终只能有 $e=4,6$。取子列固定 $e$ 和所需极限，用 $L=\log P,\ [X]=\lim\log X/L$，置 $r=[H],\ [y]=1+w$。则

$$
 \boxed{w>0,\qquad r+w\ge1/2,\qquad 1+w\le e r,\qquad
                              (e-2)r\le1 .}                      \tag{1}
$$

因此当 $e=6$ 时 $5/4\le[y]\le3/2$， $3/14\le r\le1/4$。当 $e=4$ 时 $r\ge3/10$。对每个固定 $C$，满足 $y\le CP$ 的此类反例只有有限多个。定理不排除界内整数。

由最大底数稿，这里的 $y$ 必是唯一从高次行收到大额输入的 $v$。在原记号下，本定理同时检查 $v=t$ 与 $v=u$，也允许互供等式中 $s<p$ 和 $s>p$ 两种方向。

**后续加强。** [下一篇](three-sixth.md)用同一假设排除六次来源的无穷子列，并把四次来源的下界提升到 $r>1/3$。

## 1. 归一化和两个符号

由 $P,S,y\equiv1\bmod6$ 和 $P\mid f(S),f(y)$，有实际整数 $m$ 满足以下一式，

$$
 \begin{array}{lll}
 (+)& y=S+mP,& m\equiv0\bmod6,\quad m\ne0,\\
 (-)& y=mP-S-1,&m\equiv3\bmod6.
 \end{array}                                                     \tag{2}
$$

由[互供稿](three-mutual.md)中 $S/P$ 的两个区间及对缺份的计算，有 $y\gg P$。若 $y$ 来自高次行，则按[最大底数稿](three-maximum.md)确有 $y=v$。两个可能的 $y$ 在原尺度下分别大于 $2.74p$ 与 $0.86p$。所以 $w\ge0$， $h(m)=wL+o(L)$，这里 $h$ 表示有理数的对数高度。由 $M<1.67p$ 得 $(e-2)\log H\le L+O(1)$。

若 $e\to\infty$，则 $D_0=H^{e+1}$ 满足 $\log D_0\asymp L$ 且 $\log\operatorname{rad}D_0=o(L)$，又 $y\mid D_0-1$。由[双极点路径引理第二类](../odd-perfect-e6-e10/research/e6-paths.md)及[返回稿第 1 节的输入核对](three-return.md)，从 $D_0-1$ 经 $y$ 走到 $P$ 不可能。以下 $e$ 固定。因此 $1+w\le er,\ 0<r\le1/(e-2)\le1/2$。

在互供圆锥曲线

$$
              P^2+P+S^2+S+1=5PS
$$

上取导子 $\partial$，令

$$
        \partial P=2S+1-5P,\qquad \partial S=5S-2P-1 .
$$

对偶微分 $\xi=dP/(2S+1-5P)$ 无仿射零极点，仅在两个无穷远点有单极点。直接在[单位参数](three-annulus.md)代入可得它是 $dz/z$ 的常数倍。对小高度域 $k$ 令导子为零。

## 2. 先确定超越基

在 $P,S,H,y$ 生成的数列域取小高度域 $k$，令 $K=k(P,S)$。沿用[共同曲线第 3 节](common-curve.md)和[稀疏路径稿第 2 至 4 节](sparse-path.md)的对数形式及高度估计。这里所有模型都取固定维数、有理点次数上限一。沿对角子列保证固定非零有理函数最终不消失，固定模型的例外集最终避开。边界包括小高度超越基的 $0,1,\infty$，底圆锥曲线的两极，以及所用整数坐标 $H,y,m$ 与实际整数商的极点。其截断计数是 $o(L)$。总丰沛高度为 $O(L)$，对每个固定模型依次减小正误差。以下顶次形式均省略前置的小高度超越基的对数外积。

若 $y$ 超越于 $K(H)$，取 $\xi$，在 $H$ 超越于 $K$ 时另取 $dH$，最后取 $d\log y$。这是非零顶次对数形式，至多另需 $H^*(\infty)$，费用至多 $rL+o(L)$。确实 $y=0$ 在边界外迫使 $F_{e+1}(H)=0$，当 $H$ 被选入时 $dH$ 的限制为零。当 $H$ 已代数于 $K$ 时，取范数、清分母给此前坐标的非平凡关系，故前缀微分在该除子上的限制也为零。另将 $f(y)/P$ 的零点加入边界，增加计数至多 $(1+2w)L+o(L)$。以 $d\log(f(y)/P)$ 换掉最后一项，得到同丛截面，二者之比是

$$
                          \frac{y(2y+1)}{f(y)} .
$$

其高度为 $2(1+w)L+o(L)$，从而 $1\le r$，矛盾。故 $y$ 代数于 $K(H)$。

若 $H$ 也代数于 $K$，则[二进圆的传递](three-annulus.md)沿 $H\to y\to P$ 反推给 $r\ge1$，仍矛盾。因此 $H$ 超越于 $K$。取 $\partial H=0$ 延拓上述导子，再沿可分代数扩张唯一延拓。

## 3. 只花一次 H 的高度

取顶次形式 $\Omega=dH\wedge\xi$。由 $y\mid F_{e+1}(H)$， $dH\wedge d\log y$ 也是同丛截面。注意这里不再把 $f(y)/P$ 的零点列入边界。令

$$
                       D=\frac{\partial y}{y} .
$$

由截面之比及定理 A， $h(D)\le rL+o(L)$。还可得

$$
                    \log\operatorname{den}(\partial m)
                                      \le rL+o(L).              \tag{3}
$$

具体地， $\Omega$ 的有效零除子高度至多 $rL+o(L)$，而 $dH\wedge dm=(\partial m)\Omega$ 额外允许 $m^*(\infty)$。在有限处相加，后一除子的贡献为 $\log\operatorname{den}(m)+O(1)=O(1)$。这就给出 (3)。本步只控制分母，不把 $m$ 的实处大小设为有界。

于是 $D$ 及 $\partial m$ 的分母最终都小于 $P$。对 (2) 求导，按 $\partial y=yD$ 在实际素数 $P$ 处计算，得

$$
 \begin{array}{ll}
 (+)& S(D-5-2m)+1-m\equiv0\bmod P,\\
 (-)& S(D+2m-5)+D+m+1\equiv0\bmod P .
 \end{array}                                                     \tag{4}
$$

将相应一式乘 $D$ 的正分母得到 $a_0 S+b_0$，则 $\log\max(|a_0|,|b_0|)\le(r+w)L+o(L)$。两个系数不同时为零，否则分别有 $m=1$ 或 $m=6$，均违反 (2)。由 $P\mid f(S)$ 得

$$
                  P\mid a_0^2-a_0 b_0+b_0^2 .
$$

右边是正整数，故 $1\le2(r+w)$。

## 4. 排除零增量与高指数

若 $w=0$，则 $m\in k$，所以 $\partial m=0$。由 (2)， $\partial y$ 的实际值为整数。若 $y\nmid\partial y$，则 $D$ 的分母至少是 $y$，违反 $h(D)\le rL+o(L)$。故 $y\mid\partial y$。

把 (2) 中 $y$ 取零时的 $S$ 代入圆锥方程，得下列关于 $P$ 的二次式，在实际项模 $y$ 为零，

$$
 \begin{array}{ll}
 (+)& (m^2+5m+1)P^2+(1-m)P+1,\\
 (-)& (m^2-5m+1)P^2+(6-m)P+1 .
 \end{array}
$$

沿所取直线求导，所得关于 $P$ 的一次式在模 $y$ 下恰是 $\partial y$ 的正负之一。这可直接用第 1 节的导子代入。因此相应判别式

$$
                    -3m^2-22m-3,\qquad 32+8m-3m^2
$$

被 $y$ 整除。两者对整数 $m$ 都不为零，且本情形绝对值为 $\exp(o(L))$，矛盾。故 $w>0$。

当 $e\ge10$ 时 $r+w\le(e+1)/(e-2)-1=3/(e-2)<1/2$，矛盾。若 $e=8$，用 $F_9(H)=f(H)f(H^3)$，因 $y$ 是素数有 $1+w\le6r\le1$，仍矛盾。只剩四次、六次，代入得 (1) 及其余数值。
