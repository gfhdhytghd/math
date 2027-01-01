# 方向 B　互供对的两步来源只能是四次

在[互供稿](three-mutual.md)和[两步路径稿](three-two-steps.md)的条件下，取互供对的任意排列 $(P,S)=(p,s)$ 或 $(s,p)$。设高次行 $H^e$ 给一份到新的平方底数 $y\in Y$，它向 $P$ 供份，

$$
             H^e\parallel N,\quad e\ge4,\quad y\mid F_{e+1}(H),
             \quad P\mid f(y),\quad y\ne S .
$$

**定理。** 在这样的无穷反例子列上，最终只能有 $e=4$。取 $L=\log P$ 及极限存在的子列，置 $r=[H],\ [y]=1+w$，方括号表示相对于 $L$ 的对数极限。则

$$
              \boxed{1/3<r\le1/2,\qquad
                       0<w\le4r-1,\qquad r+w\ge1/2.}          \tag{1}
$$

这里与前稿一样采用题设允许的[截断 Vojta 定理 A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L269)，并用 [Fujino 定理 1.1](https://www.math.kyoto-u.ac.jp/~fujino/revisited2015-2.pdf#page=2)。这排除了六次来源的无穷反例子列，有限例外仍待处理。本篇只处理这条两步路径，允许图中同时有任意其他路径和环。

## 1. 基础域和两个偏导

由[两步路径稿](three-two-steps.md)，只需处理 $e=4,6$。仍有 $0<w,\ r+w\ge1/2,\ 1+w\le er,\ (e-2)r\le1$。反设

$$
                      (e+2)r\le2 .                            \tag{2}
$$

这包含六次的全部区间。置 $n=e+1,\ Z=F_n(H)/y,\ z=[Z]=er-1-w$。这里 $Z$ 只是本篇的正整数商。由 (2) 有 $2r<1,\ r+w<1$。

取[数列域](sparse-path.md) $E$ 由 $P,S,H,y$ 在 $\mathbb Q$ 上生成， $k$ 为其中绝对对数高度 $o(L)$ 的子域。令 $\mathcal R$ 为既约分母对数 $o(L)$ 的元素组成的环， $K=k(P,S)$， $K'$ 为 $K$ 在 $E$ 中的相对代数闭包。对角子列、固定模型及高度的约定同前稿。用到的元素均为有理数列，零或非零均按充分靠后判定。任一非零 $\mathcal R$ 元素在实处满足 $\log|x|\ge-o(L)$。

有 $P^2+P+S^2+S+1=5PS$。由前稿第 2 节， $H$ 超越于 $K$， $E$ 有限于 $K(H)$。在 $K(H)$ 上取两个固定 $k$ 的导子 $\delta$ 和下标 $H$，唯一延拓到 $E$，

$$
 \delta P=2S+1-5P,\quad \delta S=5S-2P-1,\quad \delta H=0,
 \qquad P_H=S_H=0,\quad H_H=1 .
$$

取 $\xi=dP/(2S+1-5P)$，它在底圆锥曲线上仅在两个无穷远点有单极点。取 $k/\mathbb Q$ 的超越基 $s_1,\ldots,s_b$。所有顶次形式均省略共同的前缀 $\bigwedge d\log s_i$。写 $\Omega=dH\wedge\xi$，于是

$$
              dH\wedge du=(\delta u)\Omega,\qquad
              du\wedge\xi=u_H\Omega .
$$

用前稿的两种符号和整数 $m$，有 $h(m)=wL+o(L)$，并且 $m$ 最终为正。下表定义 $c,d,b_0$ 使 $\delta y=c y+P(\delta m+d)-b_0$。

| $y$ | $c$ | $d$ | $b_0$ |
|---|---|---|---|
| $mP+S$ | $5+2m$ | $-2(m^2+5m+1)$ | $1-m$ |
| $mP-S-1$ | $5-2m$ | $2(m^2-5m+1)$ | $m-6$ |

故 $|b_0|=\exp(wL+o(L))$。

## 2. 两个表达式共用一个分母

置

$$
 D=\frac{\delta y}{y},\qquad
 E_0=\frac{P H(H-1)Z m_H-n}{y}=(eH-n)Z-H(H-1)Z_H .
$$

第二个等号用 $F_n(H)=yZ,\ y_H=P m_H$ 和
$H(H-1)F_n'(H)=(eH-n)F_n(H)+n$。定义有理顶次形式 $\Theta=\theta\Omega$，其中

$$
 \boxed{\displaystyle
 \theta=\frac{n(\delta m+d)-b_0 H(H-1)Z m_H}{y}
        =\frac{n(D-c)-b_0 E_0}{P}.}                           \tag{3}
$$

这里 $P,y$ 是不同的实际素数。两个表达式的作用是在每个有限处都可以避开分母。

**高度约定。** 在 $E$ 的固定光滑射影模型上，取约化正规交叉边界 $\Delta$，包含 $s_i$ 的 $0,1,\infty$、底圆锥的两极及 $P,S,H,y,m,Z$ 的极点。可增添任何有限个 $\mathcal R$ 元素的极点，先消解使所用函数均为态射。底的紧化可取 $K'$ 的模型，再令总空间到它为态射。边界截断计数 $o(L)$，因为上述坐标均为整数或有小分母，或整个高度为 $o(L)$。对每个固定模型取点次数上限一、丰沛高度 $O(L)$ 和任意固定的正有理误差。由定理 A，

$$
               h_{\mathcal L}\le o(L),\qquad
               \mathcal L=K_{\rm can}+\Delta.                 \tag{4}
$$

用固定的局部度量。正规化使 $h_{\mathcal L}=-\sum_v\log\|s\|_v+O(1)$，这里 $s$ 是在实际点非零有限的有理截面。全局正则截面的正对数范数之和为 $O(1)$。若额外允许 $u^*(\infty)$，则在有限处增加至多 $\log\operatorname{den}(u)+O(1)$，在实处增加至多 $\log^+|u|+O(1)$。固定坏处的常数均吸收入 $O(1)$。这是局部高度的拉回公式。对 $du$ 用这一规则，因为在极点处 $du=u\,d\log u$。

$\Omega$ 和 $D\Omega=dH\wedge d\log y$ 均为 $\mathcal L+H^*(\infty)$ 的正则截面。对后者，在边界外 $y=0$ 强制 $F_n(H)=0$，故 $H$ 在相应几何素除子上为常数，留数为零。 $E_0\Omega$ 用不含 $y$ 分母的式子，是整数坐标及 $dZ,dH,\xi$ 的多项式外积，因此有限处的正对数范数之和为 $O(1)$。对 $m_H\Omega=dm\wedge\xi$ 也成立。

取实际有理数 $D,E_0,m_H$ 的最小公分母 $U$。有联合估计

$$
              \log U+\log^+|D|\le rL+o(L).                   \tag{5}
$$

事实上在有限处取四个截面 $\Omega,D\Omega,E_0\Omega,m_H\Omega$ 的最大对数范数，实处只取前两个。总和至多 $rL+O(1)$。减去 $\sum_v\log\|\Omega\|_v$，由 (4) 即得 (5)。

**非零性。** 若 $\theta=0$，由 (3)、(5) 及 $c/b_0=O(1)$ 得 $\log^+|U E_0|\le rL+o(L)$。而 $y U E_0\equiv-nU\bmod P$ 和 $P\mid f(y)$ 给

$$
             P\mid (nU)^2-nU\cdot U E_0+(U E_0)^2 .
$$

右端严格为正，至多 $\exp(2rL+o(L))$，违反 $2r<1$。所以 $\Theta\ne0$。

## 3. 反向控制微分的大小

由 (3)，在每个有限处可使用分母为单位的表达式。两个分子乘上 $\Omega$ 在有限处的正对数范数之和均为 $O(1)$，这里用第 2 节对 $D\Omega$ 的留数检查。实处用分母 $y$ 的表达式。 $dH\wedge dm$、 $d\cdot\Omega$及 $b_0 H(H-1)Z\,dm\wedge\xi$ 除以 $y$ 后，对数范数除以 $L$ 的上极限分别至多

$$
                  r-1,\qquad r+w-1,\qquad
                  w+2r+z-1=(e+2)r-2 .
$$

三者均不为正。由 (4) 及乘积公式，得

$$
                       \sum_v|\log\|\Theta\|_v|=o(L).         \tag{6}
$$

不需要 $\Theta$ 事先在整张模型上正则。对任何 $u\in\mathcal R$，把它的极点也加入前述边界。将 $du\wedge\xi$ 和 $\Theta$ 取比，得到固定 $K'$ 的非零导子

$$
             \mathcal D u=\frac{u_H}{\theta},\qquad
             \mathcal D\mathcal R\subseteq\mathcal R,\qquad
             h(\mathcal D u)\le h(u)+o(L).                    \tag{7}
$$

有限处的估计来自 $\log\operatorname{den}(u)=o(L)$ 和 (6)，全高度估计再加实处。故对每个固定 $j$， $\mathcal D^j u$ 仍在环中，其相对高度的上极限不超过初始输入。没有对随子列变化的 $j$ 要求一致的误差。

## 4. 一个基域引理

先在 $K'$ 上处理。其在 $k$ 上的完备几何泛曲线为亏格零，任何有限个 $\mathcal R\cap K'$ 元素的极点都在底圆锥两个极点的原像上，原像各只有一点。证明如下。在 $K'$ 上用第 2 节对应的边界和 (4)。由 $\xi$ 与小高度前缀有非零对数典范截面，截面之比均在 $k$，因为两个同次截面之比的高度至多是相应线丛高度加 $O(1)$。总对数 Kodaira 维数至多为 $b$，而 $k$ 的模型以 $s_i=0,1,\infty$ 作边界有对数 Kodaira 维数 $b$，见[稀疏路径稿第 3 节](sparse-path.md)。在复数上用 Fujino 定理，因 $k$ 在 $K'$ 中相对代数闭，一般纤维不可约，故一般开曲线对数 Kodaira 维数至多为零。它至少去掉两个点，于是恰好两点且亏格为零。 $b=0$ 时直接用曲线的次数。相同的截面之比论证还给出 $\delta(\mathcal R\cap K')\subseteq\mathcal R\cap K'$，用 $du/\xi$ 并保留小高度前缀，见[稀疏路径稿第 4 节](sparse-path.md)。

**$y$ 不在 $K'$。** 否则 $\delta y\in\mathcal R$。 $y$ 为满足 $\log y=(1+w)L+o(L)$ 的素数， $D=\delta y/y$ 的既约分母至多为 $\exp(rL+o(L))$，故除以 $y$ 时这枚素数被约尽， $D\in\mathcal R\cap K'$。在上述双极点曲线上， $y,D$ 均为 Laurent 多项式， $\delta$ 为非零常数倍的 $u\,d/du$。由 $D y=\delta y$ 比较两个端点可知 $D$ 为常数， $y$ 只能是单项式。但 $y$ 为非常数且两个极点共轭，必在两端都有极点。确实底圆锥两极由 $\sqrt{21}$ 分裂，而 $k$ 中代数于 $\mathbb Q$ 的元素只有有理数。

**圆分限制。** 对 $e=4,6$ 都不存在 $J\in\mathcal R\cap K'$ 使 $F_{e+1}(J)/P\in\mathcal R$。此商也在 $K'$ 中。在上面的双极点表示中必有

$$
                            P\mid F_{e+1}(J)                   \tag{8}
$$

作为 Laurent 多项式整除。按[返回稿第 1、2 节](three-return.md)，互供对来自相邻的递推项。若 $P,S$ 交换次序，反转递推即可。置 $K_2=\mathbb Q(\sqrt{21}),\ \lambda=(5+\sqrt{21})/2,\ A_0=1+\sqrt{21}/7$，可取

$$
                 3P=1+A_0 v+\overline{A_0}/v,\qquad
                 v=\lambda^j\quad\text{在实际点}.
$$

两个极点在 $kK_2$ 上分别有唯一定义的原像，给出有理参数 $u$ 和 $v=c u^d$， $d\ge1$。将系数和等式在充分靠后的实际项特化，均在 $K_2$ 内，参数实际值非零。可把 $c$ 换成单位 $\lambda^i$，因为 $j\equiv i\bmod d$ 时 $c/\lambda^i$ 是 $K_2$ 内的 $d$ 次幂。这只是在每一项重新缩放参数，见[固定参数稿第 1 节](double-path.md)。

二在 $K_2$ 内惰性，剩余域为 $\mathbb F_4$。 $P$ 的两个 $v$ 根在该完备化中，赋值为 $1,-1$。这是因为两端系数赋值为一，中项为单位，两个不同斜率各占一个根。对 $v=\lambda^i u^d$，取赋值为一的根，开 $d$ 次方是 Eisenstein 扩张，剩余域仍是 $\mathbb F_4$。在此 $u$ 处 (8) 强制出现五次或七次本原单位根。二进处奇阶单位根的阶在约化后不变，而 $\mathbb F_4^\times$ 的阶仅为三，矛盾。

## 5. 相对曲线不能只有一个极点

现在取 $E$ 在 $K'$ 上的完备几何泛曲线，极点指任意已选有限批 $\mathcal R$ 元素的极点的并，必选 $H,m,y,Z$。按第 4 节的同一论证， $E$ 的模型由 (4) 有对数 Kodaira 维数至多 $b$， $K'$ 的模型有对数 Kodaira 维数至少 $b$。后者用 $\xi$ 及依次把 $d\log s_i$ 换为 $d\log(s_i-1)$ 所得的截面之比。总空间和底可以在射影光滑模型上取态射，总空间边界含底边界的逆像。由 $K'$ 的相对代数闭性，再用 Fujino 定理。一般开曲线至少去掉一个点，因为 $H$ 非常数。故它是亏格零去掉一点或两点。以上对任意增添的有限批 $\mathcal R$ 元素都成立，几何泛纤维可用一般纤维计算亏格和去点数。

若最初这四个函数只有一个极点，则 $H,m,y,Z$ 在几何泛曲线上均为多项式。记 $H$ 的极阶为 $h>0$， $m,y$ 的共同极阶为 $j>0$，由 $F_n(H)=yZ$ 得 $j\le e h$。在该极点用 $H^{-1/h}$ 作形式参数。 $\delta H=0$，所以 $\delta m$ 的极阶至多为 $j$，而 $m_H$ 的带符号极阶恰为 $j-h$。可在代数闭系数域上逐项求导，特征零使这些导子与函数域上的唯一延拓相符。

在 (3) 第一个式子中， $n(\delta m+d)/y$ 的极阶至多 $j$，而另一项 $b_0 H(H-1)Z m_H/y$ 的极阶恰为

$$
                   j+2h+(eh-j)+(j-h)-j=(e+1)h>j .
$$

因此 $\mathcal D H=1/\theta$ 在该点有零点，且不恒为零，必在别处有极点。按 (7) 它属于 $\mathcal R$。把它加入极点表，就得到两个点。故下文总可使用去掉两点的相对曲线。

## 6. 两个极点上的导子

现在相对一般开曲线的对数 Kodaira 维数为零，故 Fujino 定理还给出总空间对数 Kodaira 维数至少为 $b$。因此存在某个正次的非零对数多典范截面 $\beta$，设次数为 $d_0$。在有理数域上也能取到这样的截面，因为全局截面空间与常域扩张相容。由 (4)， $\beta$ 的有效零除子高度是 $o(L)$。由 (6) 和局部范数相除，

$$
                          \Theta^{d_0}/\beta\in k^\times .
$$

特别是 $\Theta$ 在相对几何泛曲线上，除去底的顶次形式后，只能是非零常数乘 $dt/t$，其中 $t=0,\infty$ 是去掉的两点。确实在两个去点的射影直线上，允许这两处单极点的典范丛次数为零， $\beta$ 相应为 $(dt/t)^{d_0}$ 的非零倍数。由此

$$
                   \mathcal D=\rho\,t\,d/dt,\qquad
                       \rho\in\overline{K'}^{\,\times}.        \tag{9}
$$

先证 $\rho$ 代数于 $k$。将 $H$ 写作 Laurent 多项式，非零指数集合为 $I$， $d_1=|I|\ge1$。对整数 $a\ge1$，取

$$
             M_a=\det(\mathcal D^{a+i+j}H)_{0\le i,j<d_1}.
$$

Vandermonde 分解给出 $M_a\ne0$ 和

$$
                      M_a/M_1=\left(\prod_{i\in I} i\rho\right)^{a-1}.
$$

每个 $M_a$ 都在 $E$ 内。由 (7) 及行列式的固定大小， $h(M_a)/L$ 的上极限有与 $a$ 无关的上界。具体地可在每处用所有矩阵元的最大范数的 $d_1$ 次幂乘固定常数，再用 $d_1^2$ 个矩阵元的高度之和控制最大值。因 $M_2/M_1\in E$，先对每个固定 $a$ 取上极限，再让 $a$ 增大，得 $M_2/M_1\in k^\times$，结论成立。

常域上的自同构在两点上或保持顺序或交换，参数相应变为常数乘 $t$ 或常数乘 $1/t$。故 $\rho$ 只可能不变或变号， $\rho^2\in K'$，从而 $\rho^2\in k$。两点各自有定义时 $\rho\in k$。以下只在 $E$ 内使用 (7)，无需对代数点用定理 A。

## 7. 投影到端项

若两点各自有定义，设 $X$ 是 $H,m,Z$ 中任一坐标， $X_i$ 表示带有 $t^i$ 的整个单项。用有限乘积

$$
          X_i=\prod_{\substack{j\in\operatorname{supp} X\\j\ne i}}
                 \frac{\mathcal D-j\rho}{(i-j)\rho}\,X
$$

即知 $X_i\in\mathcal R$。同样可先抽出常数项。若两点被交换，则用 $\mathcal D^2$ 及特征值 $j^2\rho^2$ 投影，得到 $X_i+X_{-i}\in\mathcal R$，以及

$$
              X_i X_{-i}=\frac14\left(
              (X_i+X_{-i})^2-
              \frac{(\mathcal D(X_i+X_{-i}))^2}{i^2\rho^2}
                         \right)\in\mathcal R,\qquad i\ne0 .
$$

对 $X=H$ 还有大小界。每个 $\mathcal D^a H$ 由 (7) 具有小分母，实处大小至多 $\exp(rL+o(L))$。各投影是固定个这样的项的小高度线性组合，故单项在可直接投影时仍满足这一实处上界，成对的乘积至多 $\exp(2rL+o(L))$。

若 $H$ 与 $y$ 在同一点有极点，把它记作无穷点。设它们的极阶分别为 $i,j>0$。由 $y=P m+S$ 或 $P m-S-1$，最高项为 $P m_j$。按 $F_n(H)=yZ$ 比较最高项得

$$
                       H_i^e=P\,m_j\,Z_{ei-j}.
$$

若两点各自有定义，右侧除以 $P$ 在 $\mathcal R$，故实际 $H_i$ 的既约分子被素数 $P$ 整除，与 $r<1$ 矛盾。若两点被交换，则在另一端也有同样的等式。两式相乘得 $(H_i H_{-i})^e/P^2\in\mathcal R$，与 $2r<1$ 矛盾。这里从分子推到实处大小都使用了小分母。

只剩 $H,y$ 分别在两个不同点取唯一极点。这时两点各自有定义。令 $H$ 的极点为无穷点， $y$ 的极点为零，阶为 $j>0$。 $H$ 为普通多项式，其常数项 $H_0\in K'\cap\mathcal R$。 $F_n(H_0)$ 不为零，因为 $H_0$ 是有理数列而 $F_n$ 没有有理根。比较最低项得

$$
                         F_n(H_0)=P\,m_{-j}\,Z_j .
$$

所以 $F_n(H_0)/P\in\mathcal R$，违反第 4 节的圆分限制。

这就排除了 (2)。由于六次时 $r\le1/4$，只能留下四次，而四次满足 $r>1/3$，得 (1)。所有关于模型、微分、曲线和数列域的步骤均依赖文字论证。[Lean 核对](lean/ThreeSixth.lean)只涉及其中的代数与数值推导。
