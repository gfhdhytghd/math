# F7a　两条平方行给一份、两份时的整数界

**结论。** 用[逐例题设 F7a](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/91ac0a3293c4b66540c807f4924cb69d70a98d2f/FINITE.md#f7a--a-specific-remaining-family--一组可直接接手的整数条件)的字母。特别采用其中的输入 $BJ<z^{45/31}$。则有

$$
          \boxed{10 B^3>zJ,\qquad J<10^{1/4} z^{26/31}.}        \tag{1}
$$

只用整数关系、[逐例一](finite-core.md)的大小下限和上述乘积界。对 $R,S$ 分别给多少份、同号与否均无要求。两个平方底数的相对次序不作假设。此界是必要条件。

证明还适用于以下较宽的题设。 $e=6$， $p^2$ 给 $q$ 一份， $z^6$ 给 $p$ 两份， $\Pi$ 为 $z,p,q,u,v$ 五行的丰度积。只需

$$
  f(u)=Bz,\qquad f(v)=Jz^2,\qquad z^2\Pi=H B J,\qquad
  H\in2\mathbb Z_{>0},\qquad 3\nmid H,\qquad BJ<z^{45/31},
$$

及 $z>10^{40},\ p>z^2,\ q>z^4$， $u,v\equiv-1\bmod3$， $z$ 是异于三的奇素数。在 F7a， $H=ALd$，由 $q+1=dzu^2v^2$ 可直接核对。由于 $N$ 奇且 $3\nmid N$， $H$ 满足以上条件， $B,J$ 都是模三余一的奇整数， $J$ 不是平方，故 $J\ge7$。

## 1. 三个整数

置 $U=2u+1$，取 $\tau=\pm1$ 使 $V=\tau(2v+1)$ 满足 $V=U+2kz$， $k\in\mathbb Z$。将 $U^2+3=4Bz$ 和 $V^2+3=4Jz^2$ 相减，有

$$
  m=J-k^2,\quad mz=kU+B,\quad
  a=\frac{BU-3k}{z}=mU-4Bk,\quad
  b=\frac{B^2+3k^2}{z}=4BJ-2mB-m^2z.                             \tag{2}
$$

所以 $m,a,b$ 都为整数。 $a\ne0$，因为 $3\nmid BU$。 $m\ne0$，因为 $J$ 不是平方。

现在反设 $10B^3\le zJ$。记 $r=\sqrt{B/z}$。乘以 $B$ 再用乘积界，得到

$$
  B^4<z^{76/31}/10,\quad r< z^{-6/31}<10^{-7},\qquad
  Br/\sqrt J\le1/\sqrt{10}.
$$

$|k|\le\sqrt J+r<1.001\sqrt J$，而 $3|k|/z<4z^{-17/62}<0.001$。由 $a\ne0$ 和 $U<2\sqrt{Bz}$ 得 $2B^{3/2}/\sqrt z>0.999$，所以 $B>0.6z^{1/3}$。另外

$$
 m=UV/(2z^2)-B/z+3/(2z^2),\qquad
 |m|<2.001 r\sqrt J<2.001 z^{7/31}.
$$

故 $\operatorname{sgn} m=\tau$，且 $|m|/B<0.001$。这里 $r\sqrt J=\sqrt{BJ/z}$，上列不等式的最后一项比较只需 $z>10^{40}$。

## 2. 被夹在负二与二之间的偶数

考虑整数

$$
                  E=m^3H-4m(z+1)-8k+8B .                         \tag{3}
$$

由 $m^2 z=4BJ-2mB-b$ 及 $bz=B^2+3k^2$ 得

$$
 \frac{m^3 z^2}{BJ}=4mz-8B+
              \frac{3mB+2b}{J}-\frac{3m}{B}+\frac{3m^2}{BJ}.
$$

记 $Y=\Pi-1-1/z-1/u-1/u^2>0$。将上式乘以 $\Pi$，再用 $mU=4Bk+a$ 及 $z=f(u)/B$，得到精确的余项式

$$
 \begin{split}
 E={}&4mzY+2a/B-8B(\Pi-1)\\
     &+\frac mB\left(6-3\Pi+8/u+4/u^2\right)\\
     &+\Pi\left(3mB/J+2b/J+3m^2/(BJ)\right).                    \tag{4}
 \end{split}
$$

逐项说明常数。由 $u>\sqrt{Bz}-1,\ v>z\sqrt J-1$，有 $1/u<1.001/(zr)$， $1/v<1.001/(z\sqrt J)$。取 $P_0=h_p h_q h_z$，则

$$
  1+1/z<P_0<1+1/z+5/z^2,\qquad
  Y=(P_0-1-1/z)+ (h_u-1)(P_0-1)+P_0 h_u(h_v-1) .
$$

所以 $zY<5/z+2/u+2/\sqrt J$， $\Pi<1.001$， $B(\Pi-1)<2r$。因 $u>B$，有

$$
 \begin{aligned}
 |4mzY|&<20|m|/z+8|m|/B+8|m|/\sqrt J<0.009,\\
 |2a/B|&\le 2U/z+6|k|/(Bz)<5r,\\
 \left|\frac mB(6-3\Pi+8/u+4/u^2)\right|&<0.004 .
 \end{aligned}
$$

第二式也可用 $|k|<1.001 z^{45/62}$ 及 $B>0.6z^{1/3}$ 验证。最后，由 $k^2<1.003 J$，

$$
 \begin{aligned}
 3|m|B/J&<6.003/\sqrt{10}<1.9,\\
 2b/J&< 2 B^2/(zJ)+7/z
       \le 2r/\sqrt{10J}+7/z<r,\\
 3m^2/(BJ)&<13/z .
 \end{aligned}
$$

将上述各界代入 (4)，得 $|E|<2$。因 $H$ 偶，必有 $E=0$。

## 3. 两种符号都不能取零

若 $\tau=1$，则 $k=(v-u)/z\equiv0\bmod3$， $m\equiv1\bmod3$。由 (3) 得 $E\equiv H\bmod3$，与 $3\nmid H$ 矛盾。

若 $\tau=-1$，则 $m<0$。在 (4) 中， $4mzY$、带 $m/B$ 的整项和 $3mB\Pi/J$ 都严格为负。剩余各项也满足

$$
           E<5r-8B/u+1.001(r+13/z)<0 ,
$$

因为 $B/u>r$。故 $E$ 同样不能为零。这证明第一项严格不等式。最后将 $zJ<10 B^3$ 乘以 $J^3$，用 $BJ<z^{45/31}$，即得第二项。
