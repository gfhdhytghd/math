# 上游新版复核 · 六次端点的最后一个等号与十次入口表

[返回汇报页](README.md) · [上游版本 1670dbc](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/1670dbc16183b6b92de48aa6d7151634d17e1b39) · [运行日志](upstream-replay.log) · [本页复算程序](review.py)

本页补充两份 PDF，核对上游后续公开的脚本。六次部分把最后一个弱不等式解集写成显式区间。十次部分逐项核对重新生成的标签及本稿索引。上游的曲线、选盘和费用引理仍作为输入。

## 1. 六次端点

上游[端点补证](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/1670dbc16183b6b92de48aa6d7151634d17e1b39/sixEndpoint.md)取 $R=17/15$。复跑其 [sixEndpoint.py](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/blob/1670dbc16183b6b92de48aa6d7151634d17e1b39/sixEndpoint.py) 时，三组测试各有 32 种行型通过大小筛选。只用弱界时余下 1 种来源分配。单独加入严格费用界或单独加入 20 行的严格次数界，余项均为 0。

### 严格号从哪里来

高 $Q$ 分支假设 $Q>673/90$，沿用上游的 $2P<8$ 和 $Q\ge4+2R+\gamma$。由 $Q\le2P$ 得 $\gamma<4-2R=26/15$。这里若只用 $Q<8$，也已足够。三份输入合计至少 $2+R$ 且其中一位供给者至少六次时，费用下界恰是 $(2+R)/2+1/6=26/15$。上界的严格号排除了相等。联合扣除处的阈值也恰好是 $14-11R-(1+R)/4=1$，仍要用上游的严格上界。

在 $Q\le673/90$ 下， $\gamma\le Q-4-2R\le109/90$。两个不同四次供给者的大小分别至少为 $1/4$ 和 $17/60$，剩余费用因此至多为

$$
\rho=109/90-2(1/4+17/60)=13/90.
$$

采用上游第 3 节的分母估计，两个不同底数所需的费用比该上限至少多出

$$
1/16+17/240+119/9600-13/90=37/28800>0.
$$

若仅有一份分母，原稿两种情形的上界分别为 $517/540<1$ 和 $137/300<1/2$。这些比较都留有正间距。具体的供给分类和分母引理见上游第 2、3 节。

### 弱界留下的全部高度

在上游第 4 节的**线性必要条件**内，唯一留下的分配是 $(K,K_Z)=(1,0)$，行型依次为 `20.11.01`，来源依次为 `Qe, QQ, QJ`。这里 $Q$ 表示来自 $q+1$ 的输入， $\mathrm e$ 表示外部输入。令 $x=x_{01}, y=x_{11}, z=x_{20}$。这一个分配在弱界下的解集正好是

$$
z=17/15,\qquad 1/2\le x\le 109/180,\qquad
47/15\le x+2y\le301/90.
$$

1. 20 行给 $Z$ 两份，故 $z\ge R$。它收一份外部输入且 $K=1$，弱费用界给 $z\le R$。两式强制 $z=R$。
2. 行大小的下界是 $x\ge1/2$ 和 $y\ge(1+R)/2$。三行中有一行至多 $109/180$，只能是 $x$。因此 $x$ 也是最小值。
3. 写 $c_{01}=2x-1$、 $c_{11}=2y-1-R$、 $c_{20}=2z-2R=0$。三行余量条件 $x\le c_{01}+c_{11}+c_{20}$ 和移位条件 $2x\le2c_{01}+2c_{11}+c_{20}$ 都化为 $x+2y\ge2+R$。
4. 输入 $Q$ 的总额给 $x+2y+z\le403/90$。代入 $z=R$，便有上式的右界。反过来，区间已保证 $y\ge(47/15-109/180)/2>(1+R)/2$、 $x\le9/10$、 $z\le109/60$ 和 $1+z\le1681/720$。其余成对限制不适用于这三种不同的行型。

例如 $(x,y,z)=(1/2,79/60,17/15)$ 满足所有弱条件。它只说明这组线性条件可行，不代表存在对应的奇完全数。严格费用界要求 $z<R$。另一路在特征零单极点参数上由 $Z^2\mid X^2+X+1$ 推出 $Z\mid X'$，故 $\deg X>\deg Z$，即 $z>R$。任一路都与 $z=R$ 冲突。第二路须先把 20 行的底数 $X$ 放到同一条曲线上。

## 2. 十次入口表和索引

上游[最小复算环境](https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10/tree/1670dbc16183b6b92de48aa6d7151634d17e1b39/e10)从 630 项出发，前置筛选分别去掉 312、173、6 项，余 139 项。再去掉 98、18 项，余 23 项。按编号逐字段比较，重新生成的 139 行与[入口表](e10-labels.csv)一致。该表与原稿版本 `5d6a418` 的表逐字节相同。

[逐项索引](label-index.csv)列出全部 23 个编号，保留上游的 `open` 状态。QQ 的 4 项指向[双收稿第 7 节](research/e10-qq.md)。QE 的 19 项指向[共同归约](research/e10-reduction.md)中各自首次排除的位置。第 1 节要求 $K+k=4$，第 2 节只留下 $k=1,2$，第 3 节处理这两项。复算脚本核对编号、参数、文件和节号。证明所用的不等式及其适用条件仍需数学复核。

## 3. 复算步骤

只核对本页的有理数计算和逐项索引时，在本目录运行 `python3 -B review.py`。另核对新版上游时，以下命令在临时目录下载固定版本。上游的 Python 程序要求启用断言。

```sh
up=$(mktemp -d)
git -C "$up" init -q
git -C "$up" fetch --depth=1 https://github.com/undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10.git 1670dbc16183b6b92de48aa6d7151634d17e1b39
git -C "$up" checkout -q --detach FETCH_HEAD
(cd "$up" && node sixSHigh.cjs && node sixX.cjs && python3 sixEndpoint.py && python3 checkE10Labels.py && node e10/replay.cjs)
node "$up/e10/replay.cjs" --emit > "$up/regenerated.csv"
python3 -B review.py "$up/regenerated.csv"
```
