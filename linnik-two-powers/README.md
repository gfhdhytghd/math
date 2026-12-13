# 素数加两个 2 的幂

[主定理](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport.lean) · [证明模块](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/) · [官方提交 26805078](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/26805078dd2a99cb0560b7b0cf4a298af64ccb7e) · [核验记录](verification.json)

对每个充分大的偶数 $N$，记 $U_N$ 为 $0<m<N$ 的所有正奇数组成的集合。在这些奇数中，至少三分之二可以写为

$$
m=p+2^a+2^b,\qquad p\ \text{为素数},\qquad a,b\ge 1.
$$

两个指数可以相等。同一个 $m$ 即使有多种表示，也只计一次。

## 为什么比例有用

令 $S_N\subseteq U_N$ 为有上述表示的奇数集合。反射 $m\mapsto N-m$ 是 $U_N$ 上的双射，因此

$$
|S_N\cap (N-S_N)|\ge 2|S_N|-|U_N|\ge |U_N|/3.
$$

对交集中的每个 $m$，将 $m$ 与 $N-m$ 的表示相加，就得到 $N$ 的一个两素数加四个 2 的幂的表示。这是主定理的推论。Lean 入口直接证明的是覆盖比例。

## 阅读证明

1. [TwoCost.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoCost.lean) 给出周期权重的存在性。[TwoWheelMean.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoWheelMean.lean) 处理均值。
2. [TwoGridLimit.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoGridLimit.lean) 给出二阶矩上界。主定理使用 $1.4996<3/2$。
3. [TwoSupport.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoSupport.lean) 把矩估计转为不同奇数的计数下界。

[TwoMinorKernel.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoMinorKernel.lean) 与 [TwoBricks.lean](lean/Conjectures/Goldbach/LinnikDoublePowerTwoThirdsSupport/TwoBricks.lean) 使用上游的 `New.grh`。相关问题见 [Goldbach Frontier 的 Linnik 表示问题](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/STATEMENTS.md#23-linnik-representations-with-powers-of-two)。

## 复核

按[仓库说明](../README.md#复核-lean-证明)准备上游环境。在该快照的 `lean/` 目录运行以下命令。

```sh
lake build Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport
printf 'import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport\n#print axioms Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport\n' | lake env lean --stdin
```
