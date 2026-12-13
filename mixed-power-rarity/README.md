# 平方加立方的多重表示

[主定理](lean/Conjectures/Goldbach/AlpogeResearchMixedPowerRarity.lean) · [证明模块](lean/Conjectures/Goldbach/AlpogeResearchMixedPowerRarity/) · [官方提交 1e16ae4b](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1e16ae4b5e8cd23761ff226c5c96de217488a64e) · [核验记录](verification.json)

对正整数 $n$，令 $r(n)$ 为满足下式的正整数对 $(a,b)$ 的个数。

$$
a^2+b^3=n,\qquad \gcd(a,b)=1.
$$

对每个 $\varepsilon>0$，存在阈值 $X_0$，使每个整数 $X\ge X_0$ 都满足

$$
\#\{1\le n\le X:r(n)\ge 3\}\le X^{1/2+\varepsilon}.
$$

每个固定的 $a$ 至多对应一个正整数 $b$。因此，Lean 中按不同的 $a$ 计数与按不同的整数对计数一致。结论限制的是有至少三种表示的整数总数。

## 阅读证明

1. [FinishCount.lean](lean/Conjectures/Goldbach/AlpogeResearchMixedPowerRarity/FinishCount.lean) 为每个满足条件的 $n$ 选取三种表示，并把它们编码为一个有理点。点的第一坐标保留 $n$。
2. [DenseFinish.lean](lean/Conjectures/Goldbach/AlpogeResearchMixedPowerRarity/DenseFinish.lean) 从假设过大的点集中选取稳定子集，排除例外情形。
3. [ChartAdapt.lean](lean/Conjectures/Goldbach/AlpogeResearchMixedPowerRarity/ChartAdapt.lean) 结合局部坐标、行列式和筛选估计，排除剩余的稠密情形。

这个命题由平台独立拟定。证明复用了社区项目 [PolynomialTripleCollisions](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/585490d3b2685af7c4e47cdafb176aa996d10b73/lean/Conjectures/Goldbach/PolynomialTripleCollisions) 中的模块。

## 复核

按[仓库说明](../README.md#复核-lean-证明)准备上游环境。在该快照的 `lean/` 目录运行以下命令。

```sh
lake build Conjectures.Goldbach.AlpogeResearchMixedPowerRarity
printf 'import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity\n#print axioms Conjectures.Goldbach.AlpogeResearchMixedPowerRarity\n' | lake env lean --stdin
```
