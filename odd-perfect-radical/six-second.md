# 六次交叉供给　两份已经足以作二进递降

在 S1c 的双极点分配中，若三在分裂两极的实二次域内不分歧，则无穷反例子列不存在。仍用[六次单份稿](six-simple.md)的共同条件和题设的截断 Vojta 定理 A。这里 $g=0,h=2$， $W^2\mid q+1$。本篇先用三进结果得到数值输入，再把[旧稿的三份递降](../odd-perfect-e6-e10/research/e6-laurent.md)改到两份。两份时出现的等号须另证。

## 1. 两种份额分配给出同一组数值条件

由[三进重数稿](six-cubic.md)， $R\le1$， $K_Z\le2$，实际给 $W,Z$ 供份的外部行的费用分别至少为 $1/2+R/4,\ R-1/4$。现有以下三种可能。

* $K=2$。两条外部行不同，合计至少 $1+R/2$。又有 $K_Z=0,\ m_Z=3$，故按[六次单份稿](six-simple.md)至少有一条混合行。此处 $m_W=2$，不使用四条行的结论。
* $K=1,\ K_Z\ge1$。来自不同底数的这两份要付至少 $1/4+5R/4$，兼付时至少 $1/2+R$。
* $K=1,\ K_Z=0$。此时 $m_W=m_Z=3$，由[四条行稿式 (1)](six-four.md)，扣除实际给 $W$ 付款的外部行后，剩余费用至少 $R$。故 $\gamma\ge1/2+5R/4$。

后两种都有 $m_W=3$，故也有混合行。综上， $\gamma\ge1/4+5R/4$。用 $\gamma\le6R-4$ 得 $R\ge17/19$。写 $j=4R-P$，由 $Q=2P-\omega\ge2R+4+\gamma$ 得

$$
 \boxed{\quad
 17/19\le R\le1,\quad 2P>8-R,\quad P>3R,\quad
 2j+\omega=8R-Q\le1/2,\quad Q-4R>3 .\quad}                     \tag{1}
$$

例如 $3R+\gamma\ge1/4+17R/4>4$，给出第二项。

## 2. 排除 $W$ 的二进范数大于一

用[消去全部大范数行](binary-exits.md)的记号。 $p,Z,q$ 都是单位范数。若 $W$ 范数大于一，则 $\omega=0$，由 $P>3R$ 得 $\bar J=1$，且

$$
                \bar p=F_5(\bar Z),\qquad
                \bar q+1=\bar p(\bar p+1)=\bar p\bar Z(\bar Z+1)^3 .
$$

混合行 $X$ 给 $W$ 供份，其范数也大于一，因为单位范数的非欧拉行不能给大范数行供份。 $W,X$ 各给 $Z$ 一份，故消去式给 $\bar Z^2\mid\bar q+1$。这与上式及 $\gcd(\bar p,\bar Z)=1$ 矛盾。

因此 $p,Z,W,J,V,A,q$ 均可在同一实际单位圆直接约化，且两端保留。以下只在特征二的 Laurent 环内计算，省略横线。用 $|D|$ 表示非零 Laurent 多项式的指数跨度，以当前 $W$ 的跨度归一。说支集在大小 $b$ 的中心区间内，是指该区间的中点为零，长度按同一单位为 $b$。若另给中心，则将区间平移。 $B=A+1$ 的支集在大小 $\omega$ 的中心区间内，允许为零。其余条件为

$$
            pJ=F_5(Z),\qquad p Z V=F_7(W),\qquad
            W^2\mid G=p^2+p+B .                                \tag{2}
$$

各坐标的跨度为 $P,j,R,1$ 等，且都有对称两端。

## 3. 两个底数必须都是平方

置 $\partial=U\,d/dU$， $U$ 暂指 Laurent 参数。旧稿的恒等式为

$$
\begin{aligned}
 \Delta
 &=\partial\big((Z+Z^6)(W+W^8)\big)\\
 &=(\partial Z)(W+W^8)+(Z+Z^6)\partial W\\
 &=(pZ)^2\partial\big((Z+1)J W(W+1)V\big).
\end{aligned}
$$

最末的导数支集在大小 $8-R-2P\le0$ 的中心区间内。它只有奇指数，故必为零。若 $\partial Z\ne0$，第二行第一项跨度至少是八，另一项跨度至多 $6R+1\le7$，不可能。因此 $\partial Z=\partial W=0$。取

$$
                             Z=X^2,\qquad W=Y^2.
$$

以下字母 $X,Y$ 只表示这两个平方根。

## 4. 从两份推出更小的平方

由 (2) 有 $J\partial p=p\partial J$， $W^2\mid \partial p+\partial B$。若 $\partial J=0$，则 $\partial p=0$，又因 $\omega<2$ 有 $\partial B=0$。此时 $p,B,Z,W,J,V$ 都是平方，能将 (2) 中每个量同时开平方。归一化后 (1) 不变。故只需排除 $\partial J\ne0$，否则可无限次平分 $W$ 的正整数跨度。

反设 $\partial J\ne0$。置 $L=J\partial B/\partial J$。用 $W^2\mid p\partial J+J\partial B$ 消去 $p$，得

$$
                    W^2\mid (\partial J)^2(L^2+L+B).
$$

右边支集在大小 $2j+2\omega<2$ 的中心区间内，故 $L^2+L+B=0$。由首一性 $L$ 是 Laurent 多项式，在两端比较得其支集在大小 $\omega/2$ 的中心区间内。 $L\ne0$，否则 $W^2\mid p\partial J$ 与 $p,W$ 互素且 $j<2$ 矛盾。又 $\partial L=\partial B$，故 $\partial(LJ)=0$， $p/L$ 是有理函数的平方。于是可写

$$
             p=H M^2,\qquad L=H D^2,\qquad
             b=|H|\le\min(j,\omega/2),\qquad \partial H\ne0 .
$$

具体地取 $H$ 包含两者所有奇重的非零根各一次，并用单项式调整零点处奇偶性。因 $pJ$ 为平方， $H\mid J$。 $\partial p\ne0$ 给出 $\partial H\ne0$。

由 $Y^4\mid(p+L)(p+L+1)$，取最低次数的首一普通多项式 $E$，使

$$
                     N_1=E(M+D)/Y^2
$$

为 Laurent 多项式。其根只在 $Y$ 的非零根中。若 $E$ 在一点需要补 $k$ 阶， $Y$ 在那里有 $m$ 阶，则 $k\le2m$， $p+L$ 不消失，否则已由它承担 $4m$ 阶。这里 $H$ 是单位，因 $p,W$ 互素。故 $p+L+1$ 至少有 $4m$ 阶。求导得 $(\partial H)(M+D)^2$ 至少有 $4m$ 阶，且 $M+D$ 在此为单位。因此 $E^2\mid\partial H$， $2e\le b$，其中 $e=|E|$。

因 $M\mid F_7(Y)$，有 $Y^7\equiv1\bmod M$。从 $Y^2N_1=E(M+D)$ 得

$$
                       M\mid N_1^2+Y^3(ED)^2.                  \tag{3}
$$

记 $m_0=|M|=(P-b)/2$。若 $H,E$ 的区间中心分别为 $\eta,\epsilon$，那么 $M,D$ 的支集都在中心为 $-\eta/2$ 的区间内，长度上界分别为 $m_0,(\omega/2-b)/2$。故 (3) 的两项有同一支集区间中心 $2\epsilon-\eta$，其长度上界分别为

$$
\begin{aligned}
 &2e+P-b-2\le P-2\le m_0,\\
 &3/2+2e+\omega/2-b\le3/2+\omega/2<m_0 .
\end{aligned}                                                     \tag{4}
$$

这里第一行用 $P+b\le P+j=4R\le4$，第二行用 $P-b-\omega\ge Q-4R>3$。

若 (3) 右端为零，则 $Y^3$ 为有理函数的平方，从而 $Y=D_0^2$， $D_0$ 为 Laurent 多项式。此时 $M=D(1+D_0^7)$。 $D_0$ 有正负两端， $D_0+1$ 有非零根，代入给 $M=0,\ Y=1$，违反 $M\mid F_7(Y)$。若右端非零，则 (4) 第一行必须处处取等。

## 5. 用指数奇偶性排除等号

此时 $R=1,\ b=j=4-P,\ 2e=b$。因 $H\mid J$ 且跨度相同， $H$ 可直接取 $J$。确实两者相差可逆单项式， $pJ$ 为平方使该单项式自身也为平方。相应调整 $M,D,N_1$ 后有

$$
                JM=F_5(X),\qquad L=JD^2,\qquad |M|=2-j .
$$

由 $E^2\mid\partial J$ 及同跨度知两者只差可逆单项式， $\partial J$ 有完整的对称两端。又 $j>0$，否则 $\partial J=0$。由 (3) 和 (4)，其右端只能是 $M$ 乘一个可逆单项式。乘回 $Y^4$、约去 $M$，用 $E^2$ 与 $\partial J$ 的关系，得到

$$
          (\partial J)\left[M+(Y+1)\frac{F_7(Y)}M D^2\right]=cY^4
$$

其中 $c$ 是非零常数。确实 $M$ 有对称两端，第二项支集在更短的同中心区间内，左右两侧的区间中心都是零，故残余单项式的指数为零。

再乘 $J$ 得

$$
 (\partial J)F_5(X)=cJY^4+(\partial J)J(Y+1)\frac{F_7(Y)}M D^2 .
$$

右侧末项支集在大小至多

$$
  2j+1/2+3-(2-j)+\omega/2-j=3/2+2j+\omega/2<2
$$

的中心区间内。严格号用 $2j+\omega\le1/2,\ \omega\ge2j>0$。左侧去掉 $(\partial J)X^4$ 后也在大小 $j+3/2<2$ 的中心区间内。可是 $(\partial J)X^4$ 只有奇指数。取等式的偶指数部分，若 $J$ 有非零偶指数部分，它乘 $Y^4$ 后跨度至少为二，矛盾。故 $J=\partial J$。

现在 $J$ 的全部非零根都来自 $E$，因而来自 $Y$。另一方面 $J\mid p$， $p$ 与 $W=Y^2$ 互素。 $j>0$ 给出最后的矛盾。于是第 4 节的同时开平方不能停止，证明完成。
