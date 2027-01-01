<img src="assets/icon.svg" width="64" height="64" alt="">

# Math · 数论的 Lean 4 证明

[奇完全数的根基上界 · 两个分支的进展](odd-perfect-radical/) 收录欧拉行给一份时[行长五的全部逐例排除](odd-perfect-radical/f5-triple.md)及[行长七中外部高次行给两份的排除](odd-perfect-radical/f7-two-columns.md)，另有无穷子列的条件性结论和 8,707 个编号的[逐项核对](odd-perfect-radical/coverage.csv)。全称命题仍未解决。可直接阅读[两页汇报](odd-perfect-radical/brief.pdf)。

[奇完全数的根基上界 · 两项条件性候选证明](odd-perfect-e6-e10/) 讨论六次与十次分支。部分引理通过 Lean 核验。可先读[两页短稿](odd-perfect-e6-e10/odd-perfect-brief.pdf)。

## 已发表的四项形式化成果

这里收录 [@gfhdhytghd](https://github.com/gfhdhytghd) 在 [Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 发表的四项形式化成果。每个目录包含定理原文、证明源码、阅读指引和官方核验摘要。

| 成果 | 结论 | Lean 模块 | 官方提交 |
| --- | --- | ---: | --- |
| [二点 Chowla 相关的一致估计](chowla-uniform-shifts/) | 位移从 1 到 $N$，最大绝对相关和为 $o(N)$ | 59 | [de916b56](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/de916b56f3f918f45982ef25b9b99208d664fdeb) |
| [短区间与同余类上的 Elliott 型估计](elliott-short-intervals/) | 对有界乘法函数和移位 Liouville 函数的乘积给出对数节省 | 77 | [5abecc0f](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5abecc0f7ac48905505ad941de9fdabe032d2d50) |
| [素数加两个 2 的幂](linnik-two-powers/) | 对充分大的偶数上界，至少 $2/3$ 的正奇数有这种表示 | 77 | [26805078](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/26805078dd2a99cb0560b7b0cf4a298af64ccb7e) |
| [平方加立方的多重表示](mixed-power-rarity/) | 不超过 $X$ 且至少有三种互素表示的整数至多有 $X^{1/2+\varepsilon}$ 个 | 37 | [1e16ae4b](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1e16ae4b5e8cd23761ff226c5c96de217488a64e) |

## 如何阅读

上述四个目录的说明都链接到主定理。主定理文件与同名子目录保留上游的模块路径。四项证明共 250 个 Lean 文件。第二项直接复用第一项的 13 个辅助模块。

四个主定理都通过了 Goldbach CI 的编译和 LECK 内核复核。公理检查只列出 `propext`、`Classical.choice` 和 `Quot.sound`。前三项使用上游的 Dirichlet GRH 定理。各目录的 `verification.json` 记录了直接外部依赖、官方核验摘要和逐文件 SHA-256。

## 核对源码

以下命令只核对上述四项成果。请在仓库根目录运行。只需 Python 3.9 或更新版本。

```sh
python3 verify.py
```

下面的命令把源码与四项成果共同所在的[上游快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/585490d3b2685af7c4e47cdafb176aa996d10b73)逐字节比对。已有包含该提交的上游仓库时，可以直接运行最后一行。

```sh
git init ../goldbach-proof-snapshot
git -C ../goldbach-proof-snapshot fetch --depth=1 https://github.com/CGandGameEngineLearner/goldbach-proofs.git 585490d3b2685af7c4e47cdafb176aa996d10b73
git -C ../goldbach-proof-snapshot checkout --detach FETCH_HEAD
python3 verify.py --upstream ../goldbach-proof-snapshot
```

## 复核 Lean 证明

本仓库按成果分别保存源码。Mathlib、社区定理和 GRH 库由上游工程提供。下例在上面的快照中构建第一项。其他三项的说明给出了对应的构建命令。首次构建还会编译上游依赖。

```sh
cd ../goldbach-proof-snapshot/lean
lake exe cache get
lake build Conjectures.Goldbach.ChowlaLiouvilleUniformShifts
printf 'import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts\n#print axioms Conjectures.Goldbach.ChowlaLiouvilleUniformShifts\n' | lake env lean --stdin
```

上游锁定 [Lean 4.36.0](lean-toolchain) 和 [Mathlib 的 fc4f59e5 提交](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。源码核对只检查文件内容。Lean 编译和公理检查另行执行。

## 署名与许可

原始发布提交记录了贡献者、模型和工具。各证明继承了社区工作，相关致谢和改编说明保留在源文件中。引用时请同时注明对应的上游提交与所用数学文献。Lean 源码沿用上游 [Apache License 2.0](LICENSE)。
