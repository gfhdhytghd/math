# 十二次标记分配中三个独立的平方类

采用[标记稿第 1 节](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12_z7_marked.md)的全部条件。这里给出额外的逐例排除，不使用 abc 或 Vojta，也不区分 $s,w$ 是否直接给 $y$ 供份。

**结论。** $C,\ tJ,\ 3$ 在正有理数模平方的群中线性独立。特别地，若把 $J$ 的平方因子全部去掉得到 $j_0$，则 $t=j_0 k^2$ 的分配全部排除。 $J=1$ 时包括所有平方数 $t$。

由[两个平方](pell-direct.md)已有 $C$ 非平方且 $2w-1=u^2$， $u$ 为正整数。由[十二次行稿式 (4)](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-Divisible-by-3/blob/5ab07c39652d8378c3469bd34e1c276634ed10bb/RadicalHalf_3div_pell_e12.md)已有 $CtJ$ 非平方。因 $3\nmid CtJ$，只须再排除 $tJ$ 为平方。

令 $Z=2tr+t+J$， $M=tJ$。用 $Jp=f(r),\ s=tp+r,\ Cs=f(x),\ w=2s+x$，有

$$
 \begin{aligned}
 Z^2 &=4Ms+J^2+2tJ-3t^2,\\
 M u^2-Z^2&=2Mx+3t^2-3tJ-J^2,\\
 C u^2&=4x^2+(2C+4)x+4-C .
 \end{aligned}                                                     \tag{1}
$$

由[二阶整除式 (1)、(3)](pell-quotient.md)有 $1\le J<t<y,\ y>10^{780},\ y^2<C<y^{29/9},\ x>y^{11}$。写 $e=C/x<10^{-6}$。归一化 (1) 的后两式及首式，得到

$$
 \left|\frac{M u^2-Z^2}{2Mx}-1\right|\le e,\qquad
 \left|\frac{C u^2}{4x^2}-1\right|\le e,\qquad
 \left|\frac{CZ^2}{4Mx^2}-1\right|\le e .
$$

第一式用 $|3t^2-3tJ-J^2|<4t^2$ 及 $2t<C$。第三式用 $|J^2+2tJ-3t^2|<3t^2$ 与 $1/x+1/x^2+3Ct/(4x^2)< C/x$。对后两个比值开平方，相对误差仍至多为 $e$，因此

$$
       \left|\frac{\sqrt M u+|Z|}{4x\sqrt{M/C}}-1\right|\le e .
$$

若 $M$ 为平方，则 $B=\sqrt M u-|Z|$ 是整数。将 (1) 的第二式除以上式的分子，得

$$
 \frac{1-e}{1+e}\le\frac{2B}{\sqrt{MC}}\le\frac{1+e}{1-e}.
$$

两端平方后与一的差的绝对值都不超过 $5e$。故

$$
                  |4B^2-MC|\le 5MC^2/x
                           < 5 y^{2+58/9-11}<1.
$$

这迫使 $MC=CtJ$ 为完全平方，矛盾。此条件与 $C$ 本身非平方合用，给出所述独立性。

式 (1) 的三条恒等式由 [Lean 引理](lean/PellRange.lean)中的 `two_squares` 核对。
