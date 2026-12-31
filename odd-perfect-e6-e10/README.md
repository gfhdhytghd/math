# 奇完全数的根基上界 · 六次端点与十次分配

[两页短稿 PDF](odd-perfect-brief.pdf) · [完整研究稿 PDF，138 页](odd-perfect-e6-e10.pdf) · [在线读短稿](research/first-read.md) · [证明与源码索引](research/README.md) · [下载本目录 ZIP](https://raw.githubusercontent.com/gfhdhytghd/math/main/odd-perfect-e6-e10/odd-perfect-e6-e10.zip)

**两项条件性候选证明，供同行复核。** 六次分支的主稿把指定分配的上界推进到 $R\le 1$。十次分支的主稿对上游筛选后剩下的 23 种分配逐组给出排除论证。两页短稿各取一个可单独核查的局部引理，完整结论见长稿。

研究对象是满足 $3\nmid N$ 且 $\operatorname{rad}(N)^2\ge N$ 的假想奇完全数无穷反例子列。这里 $\operatorname{rad}(N)$ 为不同素因子的乘积， $R=\lim \log Z/\log W$。主稿沿用[上游前置引理](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/1670dbc16183b6b92de48aa6d7151634d17e1b39/PREREQUISITES.md)中的整数 abc、截断 Vojta 和指定归约。结论只涉及下列两种分配，不排除有限例外，未解决整个根基不等式或奇完全数存在性问题。

## 问题 1 · 从端点到整个上段

[原问题 #1](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/issues/1) 固定 $e=6$ 和 $(\nu,g,h)=(1,0,3)$。[上游端点补证](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/1670dbc16183b6b92de48aa6d7151634d17e1b39/sixEndpoint.md)已经给出排除 $R=17/15$ 的条件性论证。本稿进一步讨论整个区间。

- **上段。** [六次主稿第 2 至 6 节](research/e6.md)给出排除 $1<R\le17/15$ 的论证。结合入口界，候选范围收紧至 $4/5<R\le 1$。
- **端点。** “13 行”表示一条平方行给 $Z$ 一份、给 $W$ 三份。在 $R=17/15$ 时，[短稿](research/first-read.md)用上游的 $Q\ge2R+5$ 得到 $v\le49/45=R-2/45$。[长稿](research/issue-1.md)得到严格界 $v<49/45$。[另一证明](research/e6-abc.md)只用实际分配和整数 abc，得到 $v\le1809/1600<R$。
- **下段。** [单极点论证](research/e6-single-high.md)与[小代价论证](research/e6-small-cost.md)覆盖 $4/5<R\le1$，包括 $R=1$。双极点的补充论证及其额外假设单列在[研究索引第 3 节](research/README.md)。上段结论不依赖该补充论证。

## 问题 2 · 23 个未决标签

[原问题 #2](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/issues/2) 固定 $e=10$、 $5R>11$、 $g=2$、 $K_Z=\lambda=h=0$，由同一条平方行 $H^2$ 给 $Z$ 两份。上游从 139 项中先后筛掉 98 项和 18 项。余下的 23 项按 $H$ 的两份输入分类。 $k$ 表示 $H^2$ 给 $W$ 的份数。

| 两份输入的来源 | 数量 | 本稿的排除论证 |
| --- | ---: | --- |
| QQ，均来自 $q+1$ | 4 | [二进盘分析](research/e10-qq.md)给出 $Q\le5R$，再比较各行费用 |
| QE，来自 $q+1$ 和外部高次行， $k=0$ | 5 | [两列辐角与普通行数](research/e10-angles.md) · [共同归约](research/e10-reduction.md) |
| QE，来自 $q+1$ 和外部高次行， $k>0$ | 14 | [外部供给限制](research/e10-supplier.md) · [共同归约](research/e10-reduction.md) |

[十次摘要](research/issue-2.md)给出两类论证的关键不等式。[逐项索引](label-index.csv)将每个编号对应到正文和节号。表中的 `open` 表示上游筛选结果。此处保留上游原始状态。

## 怎样复核

- **上游复算。** [复核记录](upstream-review.md)列出六次端点最后一个等号的有理数例子，以及十次 139 项的逐字段比对结果。
- **精确算术。** [独立复算器](research/replay.py)用有理数重算 [1,391 份线性证书](certificates.jsonl)。证书也包括补充论证和备用推导，数量与分配数不同。
- **Lean 4.36.0。** [19 个源文件](research/lean/)编译通过。31 条定理的公理检查只列出 `propext`、`Classical.choice` 和 `Quot.sound`。[核验日志](verification.log)和[逐条输入说明](research/README.md)列明范围。两篇全文尚未完全形式化，亦未经独立同行评审。

在本目录运行以下命令。算术复算只需 Python 3.10 或更新版本的标准库。重新生成证书时，`fresh.jsonl` 必须是新文件。

```sh
sha256sum -c SHA256SUMS
python3 -B review.py
python3 -B research/replay.py certificates.jsonl
python3 -B research/check.py --export fresh.jsonl
cmp certificates.jsonl fresh.jsonl
```

使用已编译 Mathlib 4.36.0 的 Lake 工程时，在本目录设置 `MATHLIB_PROJECT` 指向该工程，执行以下命令。

```sh
src="$PWD/research/lean"
(cd "$MATHLIB_PROJECT" && lake env bash "$src/check.sh")
```

下载包另附 `research.patch`。在上游 `5d6a418` 的干净副本中执行 `git apply /path/to/research.patch`，可还原发布前的 79 个研究文件。补丁不改动上游文件。

## 来源与版本

两份 PDF 和证明正文以 [undertaker8-6 的原稿 5d6a418](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/5d6a418b321eae0690c1b947f3ef89780df9434c) 为基准。[版本记录](REVISION.txt)中第二行是研究稿发布前的本地提交。此目录将原稿链接固定到对应提交，并补充了[新版 1670dbc](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/1670dbc16183b6b92de48aa6d7151634d17e1b39)的复核记录。[入口数据](e10-labels.csv)来自[上游表格](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/1670dbc16183b6b92de48aa6d7151634d17e1b39/e10-labels.csv)。原作者的手稿和程序保留在上游仓库。
