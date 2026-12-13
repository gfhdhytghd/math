# 短区间与同余类上的 Elliott 型估计

[主定理](lean/Conjectures/Goldbach/Anon03Single.lean) · [证明模块](lean/Conjectures/Goldbach/Anon03Single/) · [官方提交 5abecc0f](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5abecc0f7ac48905505ad941de9fdabe032d2d50) · [核验记录](verification.json)

固定 $B,D>0$ 和 $0<\varepsilon<1/2$。令 $L=\log X$，$\lambda$ 为 Liouville 函数。对充分大的整数 $X$，取满足下列条件的整数参数。

- $X\le a$，$a+H\le 2X$，$H\ge X/L^D$。
- $1\le h,q\le L^B$，$b$ 为任意非负整数。

对任意满足 $f(1)=1$、$|f(n)|\le 1$ 的复值乘法函数 $f$，有

$$
\left|\sum_{\substack{a\le n<a+H\\ n\equiv b\pmod q}}
 f(n)\lambda(n+h)\right|
\le C_{B,D,\varepsilon}\,\frac{H}{q}L^{-1/2+\varepsilon}.
$$

乘法性只要求在互素的两个输入上成立。上界中的常数和起始阈值都与 $a,H,h,q,b,f$ 的选择无关。

## 阅读证明

1. [AsOne.lean](lean/Conjectures/Goldbach/Anon03Single/AsOne.lean) 与 [AsTwo.lean](lean/Conjectures/Goldbach/Anon03Single/AsTwo.lean) 分别证明 Type I 和 Type II 估计。
2. [AsCombine.lean](lean/Conjectures/Goldbach/Anon03Single/AsCombine.lean) 合并这两类估计。[AsAtypical.lean](lean/Conjectures/Goldbach/Anon03Single/AsAtypical.lean) 处理同余类内的例外集合。
3. [AsOuter.lean](lean/Conjectures/Goldbach/Anon03Single/AsOuter.lean) 将估计应用到原始区间并给出常数。证明中取 $C=3$，起始阈值依赖 $B,D,\varepsilon$。

命题来自 [OurGoldbachProofs 手稿的定理 1.1](https://github.com/OurGoldbachProofs/anon-manuscript/blob/66d7489e5d813a3902999a437c9fa6b7950aa173/elliott-extensions/03-polylog-short-interval-elliott/paper/main.tex#L63-L112)。证明直接引用[二点 Chowla 项目](../chowla-uniform-shifts/)的 13 个辅助模块。[AsTwoArcs.lean](lean/Conjectures/Goldbach/Anon03Single/AsTwoArcs.lean) 使用上游的 `New.grh`。

## 复核

按[仓库说明](../README.md#复核-lean-证明)准备上游环境。在该快照的 `lean/` 目录运行以下命令。

```sh
lake build Conjectures.Goldbach.Anon03Single
printf 'import Conjectures.Goldbach.Anon03Single\n#print axioms Conjectures.Goldbach.Anon03Single\n' | lake env lean --stdin
```
