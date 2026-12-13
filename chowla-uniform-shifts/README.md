# 二点 Chowla 相关的一致估计

[主定理](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts.lean) · [证明模块](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/) · [官方提交 de916b56](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/de916b56f3f918f45982ef25b9b99208d664fdeb) · [核验记录](verification.json)

令 $\lambda(n)=(-1)^{\Omega(n)}$，其中 $\Omega(n)$ 按重数计算素因子个数。定理给出

$$
\lim_{N\to\infty}\frac{1}{N}
\max_{1\le h\le N}
\left|\sum_{n=1}^{N}\lambda(n)\lambda(n+h)\right|=0.
$$

给定任意 $\varepsilon>0$，同一个阈值 $N_0$ 对所有 $N\ge N_0$ 和 $1\le h\le N$ 都有效。即使为每个 $N$ 选取相关性最强的位移，归一化后的绝对值仍趋于零。和式保留全部 $N$ 项，包括 $n+h>N$ 的项。

## 阅读证明

1. [CuOuterShift.lean](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/CuOuterShift.lean) 将正向位移改写为适合分解的求和区间。
2. [CuGcd.lean](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/CuGcd.lean) 按公因子分组，保留与位移的整除关系。
3. [CuTypical.lean](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/CuTypical.lean) 组合主弧和次弧估计。[CuAtypical.lean](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/CuAtypical.lean) 控制例外集合，并调用上游定理 `New.grh`。
4. [CuOuter.lean](lean/Conjectures/Goldbach/ChowlaLiouvilleUniformShifts/CuOuter.lean) 选取统一阈值，合并各部分的误差。

[OpenAI 关于二点相关的预印本](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026)讨论固定线性形式。这里的命题强调位移范围内的一致性。定理只断言上述极限，没有给出具体的收敛速度。

## 复核

按[仓库说明](../README.md#复核-lean-证明)准备上游环境。在该快照的 `lean/` 目录运行以下命令。

```sh
lake build Conjectures.Goldbach.ChowlaLiouvilleUniformShifts
printf 'import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts\n#print axioms Conjectures.Goldbach.ChowlaLiouvilleUniformShifts\n' | lake env lean --stdin
```
