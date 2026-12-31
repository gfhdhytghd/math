# 十二次 Pell 分支　两个平方与两种直接供给

只讨论 [已标记行稿第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md)的完整题设 $\,(e,m,k,Z,Z_0)=(12,0,5,7,3)$。下文的 $a,c$ 分别指 $s,w$ 直接给 $y$ 的份数。采用

$$
\begin{gathered}
 f(z)=z^2+z+1,\quad pJ=f(r),\quad s=tp+r,\quad Cs=f(x),\\
 w=2s+x,\qquad f(T)=3w^2,\qquad
 p^2+p+L=xTy^5K_5,\quad L=A+1,\qquad xv=\Phi_{13}(y),\\
 a=v_y(f(s)),\quad c=v_y(f(w)),\quad a+c\le4,\quad ac=0.
\end{gathered}
$$

这里 $y$ 是大于 $10^{780}$ 的素数， $y\nmid Ctxv$， $x,s,T,w,p$ 为不同的素数。用原稿的 $A\ge39,\ 20000J<t<0.01y,\ v\ge53,\ C<0.1y^{142/39},\ x>y^{11}$。由[平方稿第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_square.md)， $AJ^2v^{13/11}<y^{6/11}$。以下各项都是逐个整数的限制，不用 abc。特别不调用已标记行稿中以 $a=c=0$ 为前提的式 (13)。

## 1. 完全平方条件及对 $C$ 的限制

$w$ 为奇素数， $f(T)=3w^2$ 给 $3\mid 2T+1$，并有

$$
       (2w-1)(2w+1)=3\left(\frac{2T+1}3\right)^2 .
$$

两因子互素， $w\equiv1\bmod3$，所以存在正奇数 $u_-,u_+$ 满足

$$
          2w-1=u_-^2,\qquad 2w+1=3u_+^2,\qquad
          2T+1=3u_-u_+ .                                        \tag{1}
$$

取 $H=4x+C+2$，用 $w=2s+x,\ Cs=f(x)$ 展开，得

$$
 H^2-4Cu_-^2=C^2+8C-12,\qquad
 H^2-12Cu_+^2=C^2-12 .                                          \tag{2}
$$

若 $C$ 是平方，第一式左边为两个整数平方之差。其右边非零，绝对值又小于 $H$，因为 $C^2+8C+12<x$。这不可能。因此 **$C$ 必有一个奇重数的素因子**。所有 $C$ 的素因子均模三为一，且 $s\nmid C$ 由 $s=f(x)/C>C$ 得到。若所有给 $s$ 以外各列的 $x$ 行余份均成对出现，即可排除。更一般地，必有一列从 $C$ 得到奇数份，且因该列不是欧拉素数，还要从其余行得到奇数份。这里 $q\nmid C$ 是因为 $q$ 已从 $p$ 收满。

还有一对只用 $x,C$ 的 Jacobi 符号条件。由 (1) 在模 $x$ 下有 $Cu_-^2\equiv4-C,\ 3Cu_+^2\equiv4+C$。 $x\equiv11\bmod12$，故 $(3/x)=1$。事实上 $x\equiv-1\bmod3$ 及 $w\equiv1\bmod4,\ w=2s+x$ 给出此剩余类。 $w\equiv1\bmod4$ 也直接由第一式 $u_-^2\equiv1\bmod8$ 得到。每个素数 $l\mid C$ 满足 $x^3\equiv1\bmod l$，所以 $(x/C)=1$。由二次互反律和 $C>4$ 有

$$
                  \left(\frac{x}{C-4}\right)=-1,\qquad
                  \left(\frac{x}{C+4}\right)=1.                 \tag{3}
$$

具体地， $(C/x)=(-1/C)$， $(4-C\,/\,x)=(4+C\,/\,x)=(C/x)$，再用 $x\equiv3\bmod4$。 $C>4$ 用平方稿的 $C>v^{1/11}y^{8/11}/200$。

## 2. 只要 $s$ 直接供份，就有一个小模逆

设 $a>0$。定义

$$
        D_s=J^2+(J-3)t^2+Lt^4,\qquad
        E_s=t(2J+t^2),\qquad N_s=D_s^2+3E_s^2 .
$$

则

$$
 \boxed{\quad y\nmid E_s,\qquad
 y^a\mid N_s,\qquad 2s+1\equiv-D_s/E_s\pmod{y^a}.\quad}           \tag{4}
$$

证明如下。在模 $y^a$ 下记 $z=2s+1$，则 $z^2=-3$。展开 $Jp=f(s-tp)$，利用 $y\ne p$，得 $t^2p=J+tz$。代入 $p^2+p+L=0$，得到 $D_s+E_s z=0$，从而 $y^a\mid N_s$。若 $y\mid E_s$，则 $t^2\equiv-2J\bmod y$，又

$$
                  0\equiv D_s\equiv J((4L-1)J+6)\pmod y .
$$

右端正且小于 $y$，由 $A\ge39$ 和 $AJ^2<y^{6/11}$ 即得。故 (4) 中的模逆存在。记 $X_v=\Phi_{13}(y)$。由 $Cs=f(x)$ 又有

$$
        (D_s+E_s)C v^2\equiv
                 -2 E_s(X_v^2+vX_v+v^2)\pmod{y^a}.             \tag{5}
$$

因 $s$ 是模 $y$ 的三次本原根， $D_s+E_s$ 在模 $y$ 下也非零。故 $a=4$ 时，只凭 $y,v,A,t,J$ 就可确定 $C$ 的唯一可能值。取式 (5) 的最小非负余数，要求它落在 $0<C<0.1y^{142/39}<y^4$ 内。

再用 $J<t/20000,\ t>20000,\ A\ge39$，得 $0<D_s<1.027At^4$， $E_s<1.001t^3$，故

$$
                 y^a\le N_s<1.1 A^2 t^8 .                     \tag{6}
$$

用已标记行稿式 (1) 的 $t>0.87 A^2 J^4 v^2 Q/h$ 和 $hCt^2<0.068Jy^4$，其中 $Q>1$、 $h\ge1$。于是

$$
 C<\frac{0.068 y^4}{0.87^{1/4} A^{1/2} v^{1/2} Q^{1/4} h^{3/4} t^{7/4}}
   <\frac{0.073\,y^{4-7a/32}}{A^{1/16} v^{1/2} Q^{1/4} h^{3/4}} .       \tag{7}
$$

特别地， $a=3,4$ 时幂指数分别降至 $107/32,25/8$。

## 3. 从同一个模逆检查其他给份者

设 $l$ 是不同于 $s$ 的任一给 $y$ 供份的平方行底数， $i=v_y(f(l))>0$。取 $j=\min(a,i)$。两个数 $2l+1,2s+1$ 在模 $y^j$ 下平方均为 $-3$。因 $y>3$，二者之和与之差至多一个可被 $y$ 整除。式 (4) 给出

$$
                     E_s(2l+1)\equiv \pm D_s\pmod{y^j}.        \tag{8}
$$

特别当 $D_s<y^j/2$ 时，设 $l$ 对应的正整数 $B_l=E_s(2l+1)$。若 $B_l\ne D_s$，必有 $B_l>y^j/2$。若 $B_l=D_s$，则 $4E_s^2 f(l)=N_s$，故 $y^i\le N_s/(4E_s^2)$。因此在额外满足 $N_s<4E_s^2 y^i$ 时，得到

$$
                    l>\frac{y^j}{4E_s}-\frac12 .
$$

这一检验也可用于未标记行，无须知道它从哪里得到两份输入。

## 4. 当 $w$ 直接供份时

设 $c>0$。以下运算在 $\mathbb Z/y^c\mathbb Z$ 中进行。置

$$
     X_v=\Phi_{13}(y),\qquad X=X_v/v,\qquad
     Z=-C-2X-1 .
$$

本节的 $Z$ 只是一项模运算的余数。由 $f(w)/s=4s+4x+2+C$ 及 $w=2s+x$，知 $Z=2w+1$。故有

$$
              Z^2=-3,\quad Z/3\text{ 为平方},\quad
                         Z-2\text{ 为平方}.                     \tag{9}
$$

特别地 $3u_+^4\equiv-1\pmod{y^c}$。令

$$
 D_w=J+t^2+\tfrac t2(Z+1-2X),\qquad
 E_w=\tfrac18\big(5-2X+2X^2+(1-2X)Z\big)-Lt^2 .
$$

则必须有

$$
                 E_w^2+E_wD_w+L D_w^2=0 .                       \tag{10}
$$

确实， $s=(Z-1-2X)/4$，上式中的两个量即 $J+t^2+t(2s+1)$ 和 $f(s)-Lt^2$。用 $Jp=f(s-tp)$ 与 $p^2+p+L=0$ 得 $p D_w=E_w$。不必除以 $D_w$，因而保留模 $y$ 不可逆的情形。

当 $a>0$ 时，式 (1) 同样要求 $-2D_s/E_s-3+2X$ 与 $(-2D_s/E_s-1+2X)/3$ 在模 $y^a$ 下都是平方。它们分别是 $2w-1$ 和 $(2w+1)/3$。这些平方检验和 (4) 至 (10) 是可以同时使用的必要条件。目前仅靠它们仍不能排除题设的全部四份。
