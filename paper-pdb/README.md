# An Exponential Search Lower Bound for Sliding-Tile Pattern Databases

# 数字华容道中模式数据库启发式搜索的指数下界

[English PDF · 25 pages](paper.pdf) · [中文 PDF · 24 页](paper-zh.pdf) · [Main theorem / 形式化总定理](../certificate/PayerClaims.lean) · [Singleton bounds / 单块模式数量界](../certificate/RosterResult.lean)

## English

### Result and scope

For every $n\ge512$ the paper constructs a solvable standard sliding-tile puzzle with the blank in the bottom right of the row-major goal $T$. The optimum from the constructed board $S$ is $D=M(S)+2=\Theta(n^3)$, where $M$ sums the Manhattan displacements of the numbered tiles.

Let $q=\lfloor n/256\rfloor$ and $N=(q!)^q$. Every pattern retains the exact blank location. If each pattern tracks fewer than $n^2/35$ numbered tiles, a common integer budget at Manhattan cost passes **all** these projections at $S$ and on shortest paths to at least $N$ distinct intermediate boards. A pattern can charge for anonymous moves. Patterns can overlap, repeat and be chosen anew at each lookup. Prices can depend on the tracked identity or anonymous class and on any of four directions. Signed rational prices are allowed when table minima are finite. For each real tile and direction the total assigned price must be at most one.

With the maximum of Manhattan distance and the resulting sum of exact table distances, graph A*, the last unsuccessful iteration of tree IDA*, and both tests of a supplied optimal solution expand at least $N$ different states. If $B=n^2\lceil\log_2(n^2)\rceil$ is the bit length of a fixed-width array, $2^B\le N^{6\,193\,152}$. Section 3 also covers a joint estimate incorporating linear conflict, inversions and walking distance.

Changing one price argument gives a different outcome. If each price may read whether the slide crosses a fixed boundary, a fixed sum of singleton tables equals the remaining distance at every state on every shortest solution. Both verification procedures accept an optimal solution with zero expansions. This excludes table construction and lookup costs. The expansion bounds apply to the search rules in Section 2, without a time lower bound on arbitrary solvers.

### Reading the proof

|Question|Paper|Lean entry|
|---|---|---|
|Which conclusions hold on the very same board?|Theorems 1 and 3|[Geo.PDB.complete, slice, bounds](../certificate/PayerClaims.lean)|
|How can any one of quadratically many tiles pay the extra two moves?|Lemma 4|[Geo.Comb.exists_gate, quadratic](../certificate/PayerSquare.lean)|
|How are distinct intermediate states reached from a common start?|Lemma 5|[Geo.Comb.build_large](../certificate/PayerPanels.lean)|
|Why can charging anonymous moves still miss the gap?|Section 9|[Geo.Axis.Vault.pay](../certificate/PayerVault.lean) and [Geo.Axis.Panels.force](../certificate/PayerFinal.lean)|
|What do negative prices buy on arbitrary solvable boards?|Theorem 6 and Corollary 7|[Geo.Drift.finite_symmetrize](../certificate/PayerSignedGeneral.lean), [exact_conversion](../certificate/PayerSignedTight.lean) and [boundary](../certificate/PayerSignedResult.lean)|
|Why is the boundary price exact?|Theorem 8|[Geo.Cut.divide](../certificate/PayerCutResult.lean) and [no_scan](../certificate/PayerBoundary.lean)|
|How many new patterns can the conversion require?|Theorem 9 in Appendix A|[Geo.Roster.additions and necessary](../certificate/RosterResult.lean)|

Theorem 6 applies independently of the constructed family. For $n\ge2$ and width at least one, nonnegative prices per axis can dominate finite signed directional prices on **every** solvable board at once, adding at most one singleton per tile. If both signs use their entire budgets, the original patterns suffice and the sums agree everywhere. The formalization uses integer units and doubles the unit for averaging.

Theorem 9 shows that the leading constant in that singleton count is sharp. For $n\ge3$, shift the top $s=2\lfloor(n-1)/2\rfloor$ rows of the goal one place to the right, cyclically, to obtain $X$. With suitable signed prices, $s$ singleton tables give $A_{\pm}(X)\ge M(X)+1$. Matching that value on $X$ alone with nonnegative directional prices and width at most one requires tracking at least $n^2-35n+3$ distinct tiles outside the original set. This still holds if the new sum is maximized with $M$, even if all the original patterns and prices can be discarded.

The permutation construction of Sections 5–8 and the search framework also appear in the companion manuscript *Exponential Search with a Two-Move Manhattan Gap in the Sliding-Tile Puzzle*. Section 1.1 explains the overlap. This paper constructs a different lower part of the board and proves the separation between the two pricing rules. Both language versions are independent preprints using the JMLR preprint style.

### Reproduction

The standalone paper supplement includes the official style used for its recorded build. In the main and combined editions, obtain it as explained in [BUILD.md](BUILD.md) before running `assemble.py`. Without the style, run `python -B -X utf8 ../check/evidence.py` from this directory for a check of the bundled records.

Keep the sibling directories together. Run the following commands **from this directory** with Python 3.11 or later and the default assertion settings. The first command checks the existing records, file hashes, labels and citations. The second rebuilds all 220 Lean modules in a fresh directory and performs 640 axiom checks covering 635 distinct declarations. Use Lean 4.8.0 on PATH or append `--lean` and the executable path. The last five commands use only the Python standard library.

~~~text
python -B -X utf8 assemble.py
python -B -X utf8 ../certificate/verify_roster.py --show --report new-proof.json
python -B -X utf8 ../certificate/payer_area.py --check ../certificate/payer-area.json
python -B -X utf8 ../certificate/payer_replay.py --check ../certificate/payer-replay.json
python -B -X utf8 ../certificate/payer_cut.py --check ../certificate/payer-cut.json
python -B -X utf8 ../certificate/payer_signed.py --check ../certificate/payer-signed.json
python -B -X utf8 ../certificate/payer_roster.py --check ../certificate/payer-roster.json
~~~

[Cold-build record](../certificate/payer-roster-proof.json) · [File hashes](依赖清单.tsv) · [English source](paper.tex) · [Chinese source](paper-zh.tex) · [Typesetting instructions](BUILD.md)

At $n=512$ the [array replay](../certificate/payer-replay.json) checks all four choices of upper permutations, giving four distinct intermediate arrays with $M=250362$ and the same final array with $M=377116$ and $D=377118$. The [boundary check](../certificate/payer-cut.json) builds all 288 singleton tables at $n=17$. The [signed-price check](../certificate/payer-signed.json) compares values on all 181440 solvable boards of side three. The [singleton-count check](../certificate/payer-roster.json) replays all singleton routes at eleven sizes. For $n=128$, the 126 original tables force at least 11907 new patterns. These finite tests complement the general Lean proof.

For PDF checks, install the Python dependencies in [requirements.txt](requirements.txt), Tectonic and pdftoppm. Chinese typesetting uses SimSun, SimHei and KaiTi. In a working copy, `python -B -X utf8 review.py --preview` rebuilds both versions separately and compares every rendered page with the supplied PDFs. Add `--online` if the TeX cache is incomplete. The distributed PDFs and the checked rebuilds were byte-identical.

[Theorem index (Chinese)](定理表.md) · [Verification notes (Chinese)](复核说明.md) · [File inventory (Chinese)](附加文件清单.md)

## 中文

### 结论和适用范围

对每个 $n\ge512$，本文构造一个可解的数字华容道初始局面。目标局面 $T$ 中，数字块按行依次排列，空格位于右下角。初始局面 $S$ 的最短解长度为 $D=M(S)+2=\Theta(n^3)$，其中 $M$ 表示各数字块到目标位置的曼哈顿距离之和。

令 $q=\lfloor n/256\rfloor$，$N=(q!)^q$。每个模式都精确保留空格的位置。如果每个模式跟踪的数字块少于 $n^2/35$ 个，那么在 $S$ 及通往至少 $N$ 个不同中间局面的最短路径上，总数等于曼哈顿距离之和的一组整数移动次数就能同时满足**所有**这些投影的约束。模式可以重叠或重复，也可以在每次求值时重新选择。费用可按数字块的编号和四个移动方向分别设置，未跟踪的数字块归为一类，也可对它们的移动收费。只要各表的最小费用有限，就允许费用取负的有理数。对每个数字块沿每个方向的一步移动，各表分摊的费用之和不得超过一。

以曼哈顿距离之和与各模式数据库的精确距离之和两者中的较大值为估计值，图搜索 A*、树搜索 IDA* 的最后一次失败迭代和两种给定解的最优性判定算法都必须展开至少 $N$ 个不同状态。按定长数组计算输入位数 $B=n^2\lceil\log_2(n^2)\rceil$，有 $2^B\le N^{6\,193\,152}$。第 3 节还讨论了结合线性冲突、逆序数和步行距离的估计方法。

如果分摊费用时还可判断本次移动是否跨过一条固定边界，就能选定一组各自只跟踪一个数字块的模式数据库。沿每一条最短路径，各表的估计值之和都恰好等于到达目标所需的最少步数。两种最优性判定算法均可在不展开任何状态的情况下确认给定解最优。展开数不计建表和查表开销。这个下界只适用于第 2 节规定的搜索规则，不能据此推出任意算法的时间下界。

### 证明概要

|问题|论文位置|Lean 入口|
|---|---|---|
|哪些结论适用于同一个初始局面？|定理 1 和定理 3|[Geo.PDB.complete、slice、bounds](../certificate/PayerClaims.lean)|
|为什么可以从数量与边长平方同阶的候选数字块中任选一个，让它独自多移动两步？|引理 4|[Geo.Comb.exists_gate、quadratic](../certificate/PayerSquare.lean)|
|如何从同一个初始局面出发，经过不同的中间局面？|引理 5|[Geo.Comb.build_large](../certificate/PayerPanels.lean)|
|即使对未跟踪的数字块收费，为什么仍会少算两步？|第 9 节|[Geo.Axis.Vault.pay](../certificate/PayerVault.lean) 与 [Geo.Axis.Panels.force](../certificate/PayerFinal.lean)|
|对一般可解局面，允许负费用能否提高估计值？|定理 6 和推论 7|[Geo.Drift.finite_symmetrize](../certificate/PayerSignedGeneral.lean)、[exact_conversion](../certificate/PayerSignedTight.lean) 和 [boundary](../certificate/PayerSignedResult.lean)|
|为什么利用跨界信息可以得到精确估计？|定理 8|[Geo.Cut.divide](../certificate/PayerCutResult.lean) 与 [no_scan](../certificate/PayerBoundary.lean)|
|转换费用时至少需要新增多少个模式？|附录 A 定理 9|[Geo.Roster.additions 与 necessary](../certificate/RosterResult.lean)|

定理 6 不依赖前述构造。若 $n\ge2$ 且模式宽度上限至少为一，至多为每个数字块新增一张只跟踪它的模式表，就能把按方向分摊的费用转换为非负的逐轴费用，使所有可解局面上的估计值都不降低。若正反两个方向都已用满预算，则无需增加模式，转换前后的估计值在所有可解局面上都相等。形式化证明把费用统一缩放为整数，取平均时将缩放因子加倍。

定理 9 说明，新增单块模式数上界中二次项的系数已经最优。对 $n\ge3$，将目标局面的前 $s=2\lfloor(n-1)/2\rfloor$ 行分别向右循环移动一格，得到局面 $X$。适当选取允许负值的方向费用，仅用 $s$ 张单块模式表就有 $A_{\pm}(X)\ge M(X)+1$。若每个方向的费用都非负且模式宽度至多为一，即使只要求在 $X$ 上达到这一估计值，也至少要在原集合之外再跟踪 $n^2-35n+3$ 个不同的数字块。允许把新表的估计值之和与 $M$ 取较大值，并且可以舍弃原有的全部模式和费用函数，结论仍成立。

第 5 至 8 节的置换构造及搜索下界的证明框架也见于同系列稿件 *Exponential Search with a Two-Move Manhattan Gap in the Sliding-Tile Puzzle*。第 1.1 节说明两篇文章共用了哪些内容。本文重新设计了下部的布局，并在同一组局面上证明两种费用分摊规则给出的搜索结果有何区别。中英文版均为采用 JMLR 预印本样式的独立稿件。

### 复核方法

论文独立附件中有复编时使用的官方样式。在主体包与合并包内，运行 `assemble.py` 之前须按 [BUILD.md](BUILD.md) 另取样式。没有安装样式时，在本目录运行 `python -B -X utf8 ../check/evidence.py` 也能核查随附材料。

请保留各同级目录的相对位置，在**本目录**中用 Python 3.11 或更高版本执行下列命令，保留默认的断言检查。第一条命令核对现有记录、文件散列值、标签和引文。第二条命令在空目录中从源码编译 220 个 Lean 模块，对 635 个不同声明共执行 640 项公理检查。可将 Lean 4.8.0 加入 PATH，或在命令末尾用 `--lean` 指定可执行文件的路径。最后五条命令只需 Python 标准库。

~~~text
python -B -X utf8 assemble.py
python -B -X utf8 ../certificate/verify_roster.py --show --report new-proof.json
python -B -X utf8 ../certificate/payer_area.py --check ../certificate/payer-area.json
python -B -X utf8 ../certificate/payer_replay.py --check ../certificate/payer-replay.json
python -B -X utf8 ../certificate/payer_cut.py --check ../certificate/payer-cut.json
python -B -X utf8 ../certificate/payer_signed.py --check ../certificate/payer-signed.json
python -B -X utf8 ../certificate/payer_roster.py --check ../certificate/payer-roster.json
~~~

[从源码编译的记录](../certificate/payer-roster-proof.json) · [文件散列值](依赖清单.tsv) · [英文源码](paper.tex) · [中文源码](paper-zh.tex) · [排版指南](BUILD.md)

当 $n=512$ 时，[逐步核对移动序列](../certificate/payer-replay.json) 的程序遍历上部置换的四种组合，得到四个不同的中间局面，均有 $M=250362$。四条路径最终到达同一个局面，满足 $M=377116$、$D=377118$。[跨界费用检验](../certificate/payer-cut.json) 在 $n=17$ 时实际建立了全部 288 张单块模式表。[负费用转换检验](../certificate/payer-signed.json) 遍历三阶数字华容道的 181440 个可解局面。[单块模式数量检验](../certificate/payer-roster.json) 在十一个不同规模的实例上逐步核对了全部单块模式的投影路径。当 $n=128$ 时，要达到原来 126 张表的估计值之和，至少要新增 11907 种模式。一般结论由 Lean 证明，有限实例用于独立核对计算结果。

检查 PDF 需要 [requirements.txt](requirements.txt) 中的 Python 依赖、Tectonic 和 pdftoppm。中文排版使用 SimSun、SimHei 和 KaiTi。在工作副本中运行 `python -B -X utf8 review.py --preview`，即可分别重新编译两个版本并逐页与交付版对照。若 TeX 缓存尚不完整，可加 `--online`。本次复编所得两份 PDF 分别与交付版逐字节相同。

[完整定理表](定理表.md) · [复核说明](复核说明.md) · [附加文件清单](附加文件清单.md)
