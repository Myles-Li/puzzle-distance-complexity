# Worst Completions of Two Puzzle Boards with Known Optimal Solutions

[English](#english) · [中文](#中文) · [English paper, 17 pages](paper.pdf) · [中文论文，15 页](paper-zh.pdf)

## English

Two starting boards each take 12 slides to solve. Can a board made from them take 14? Figure 1 gives a $3\times3$ example. The four possible boards, in the order printed, have optimal lengths $12,12,12,14$.

### What the input allows

The input contains two explicit square tables $P,Q$ and a nonnegative budget $K$. A completion chooses one of the two listed labels in each cell and uses every label exactly once. The sliding puzzle includes the blank as a label. A move exchanges it with an orthogonal neighbor. In Loopover a move shifts a whole row or column cyclically by one cell in either direction. Both goals are in row-major order, with the sliding blank at bottom right.

Let $\mathcal{C}(P,Q)$ be the set of completions. Write $D(A)$ for the minimum number of moves from board $A$ to the goal, with value $+\infty$ for an unreachable goal. The question is whether $W(P,Q)\le K$, where

$$
W(P,Q)=\max\bigl(\{0\}\cup\{D(A):A\in\mathcal{C}(P,Q),\ D(A)<+\infty\}\bigr).
$$

Each reachable completion may use its own solution. If no completion is reachable, the maximum is zero. The two tables are essential to the reductions. The [size-only problem](../paper-size/paper.pdf) has a different input.

### Results for both puzzles

- **Worst completion, Theorems 1 and 9.** Deciding $W(P,Q)\le K$ is $\Pi_2^{\mathrm P}$-complete under polynomial-time many-one reductions. Deciding $W(P,Q)>K$ is $\Sigma_2^{\mathrm P}$-complete. The upper bound for the first test quantifies universally over candidate boards and existentially over bounded solution words. Malformed, incompatible or unreachable candidates pass automatically. Polynomial bounds on reachable distances allow either unary or binary budgets.
- **Counting, Theorem 9.** Counting reachable completions within budget is $\#\!\cdot\!\mathrm{NP}$-complete, and counting reachable completions over budget is $\#\!\cdot\!\mathrm{coNP}$-complete, both by parsimonious reductions. Each board counts once, however many solutions it has. The over-budget count stays hard under the restrictions below. With both inputs certified short, the within-budget count is positive, so it cannot represent a zero count parsimoniously.
- **Three-cell edits, Theorems 10–12.** Join completions that differ in exactly three cells. Keep only those solvable within budget to obtain $H_K$. Editing changes the starting board. Moves used to certify a vertex do not add to the edit distance. Deciding whether two specified vertices are at edit distance at most two is NP-complete even with just 16 completions, optimal solutions supplied for the pair, and distance either two or four. Deciding whether $H_K$ preserves all ambient distances is $\Pi_2^{\mathrm P}$-complete even when it is connected and its diameter is unchanged.

### What the hard instances look like

The reductions for the worst-completion problem can supply optimal $K$-move solutions for both input tables. Every completion is reachable and has distance $K$ or $K+2$. These are properties of the constructed instances. The general decision verifier need not check optimality of supplied solutions.

For a fixed integer $d\ge1$ and a growing number $q\ge1$ of universal bits, put $M=2dq$. There are exactly $2^M$ completions. The input tables differ in $3M$ cells. At most $2^q$ completions exceed the budget, so a uniform draw detects a violation with probability at most $2^{q-M}$. Every such board differs from each input in $3dq$ cells. Distinct violations differ in at least $6d$ cells. There may be no violations.

In the construction, the sliding boards start with the blank at its goal corner and each numbered tile within two grid steps of home. Each sliding board has a unique optimal first direction, which need not determine the rest of a shortest solution. The Loopover boards have odd side length.

The full edit graph of this family is the $M$-cube. For $M\ge4$, the retained graph has diameter $M$. Only pairs originally two edits apart can be stretched, and then only if both intermediate boards were removed. Their distance becomes four. This can happen only for $d=1$.

### Proofs and checks

The [sliding-puzzle paper](../paper-grid/paper.pdf), Section 9, supplies the distance construction. The [Loopover paper](../paper-loop/paper.pdf), Section 3, gives the earlier single-board construction. This paper encodes each controlled edge with three changed cells and proves a lower bound for arbitrary short solutions.

The [Lean targets](../check/targets.json) cover the finite constructions. In `uncertain`, see [short-solution decoding](../formal/SignedExact.lean), [solution words](../formal/TableRoute.lean) and [counts of violations](../formal/TableRare.lean). In `edit`, see the [sliding construction](../slider/GridMiddle.lean), [distance rule](../slider/EditDistance.lean) and [isometry tests](../slider/EditPuzzles.lean). Section 10 separates these proofs from the arguments in the papers for translating computations into formulas, bounding bit complexity and deriving the complexity classifications.

From the repository root or the top directory of the extracted package, use Python 3.11 or newer. The last command needs Lean 4.8.0. The [verifier](../check/lean_verify.py) compiles in a fresh directory without mathlib.

~~~sh
python -B -X utf8 check/editions.py paper-uncertain
python -B -X utf8 check/four_boards.py
python -B -X utf8 check/loop_tables.py
python -B -X utf8 check/lean_verify.py uncertain edit example --lean lean --jobs 1 --report uncertain-check.json
~~~

The [edition check](../check/editions.py) compares labels, references and citations. [Four boards](../check/four_boards.py) reproduces Figure 1 by breadth-first search and also reads the [five-by-five example](../check/slide24.json). [Loopover tables](../check/loop_tables.py) enumerates choices on six small graph examples, minimizes path counts, replays words and compares the [recorded results](../check/loop_tables.json). These are finite checks. The additional target `example` verifies the small illustration in Lean. [FourPaths](../formal/FourPaths.lean) checks the four exact distances and [FourBoards](../formal/FourBoards.lean) proves that no other completions exist.

The [English source](paper.tex) and [Chinese source](paper-zh.tex) share a [bibliography](references.bib). See [BUILD.md](BUILD.md) for Tectonic and the pinned JMLR style. The Chinese edition also requires SimSun, SimHei and KaiTi.

## 中文

### 数字华容道与普通 Loopover 的局面补全问题

数字华容道的两个初始局面，最少都要 12 步才能复原。如果每格都从这两个局面的相应位置选取一个编号，能否得到一个至少需要 14 步的局面？图 1 给出了一个 $3\times3$ 的例子。按图中的顺序，四个局面的最短解长度依次为 $12,12,12,14$。

### 输入与移动规则

输入包括两个表示初始局面的方阵 $P,Q$ 和非负的步数上限 $K$。补全时，每格从两张表的相应位置选取一个编号，且每个编号恰好出现一次。数字华容道把空格也计作一个编号，每步将空格与上下左右相邻的一个数字块交换。普通 Loopover 每步将任意一行或一列沿任一方向循环平移一格。两种问题的目标局面都按行依次排列，数字华容道的目标空格位于右下角。

记 $\mathcal{C}(P,Q)$ 为补全得到的所有局面的集合，$D(A)$ 为复原局面 $A$ 所需的最少步数，若目标局面不可达则取 $+\infty$。本文判定 $W(P,Q)\le K$ 是否成立，其中

$$
W(P,Q)=\max\bigl(\{0\}\cup\{D(A):A\in\mathcal{C}(P,Q),\ D(A)<+\infty\}\bigr).
$$

每个可达局面都可以单独选择解法。若补全得到的局面均不可达，最大值按零计。本文的归约需要两个具体的初始局面。[只给出边长和步数上限时的判定问题](../paper-size/paper.pdf)另有专文讨论。

### 两种问题共有的结论

- **最坏距离**。定理 1 和定理 9 表明，判定 $W(P,Q)\le K$ 在多项式时间多对一归约下是 $\Pi_2^{\mathrm P}$ 完全的，判定 $W(P,Q)>K$ 是 $\Sigma_2^{\mathrm P}$ 完全的。证明前一个问题的上界时，先全称量化候选局面，再要求存在一个满足步数上限的解。若编码格式有误、局面不符合两张输入表的限制或局面不可达，则验证直接通过。可达局面到目标局面的距离有多项式上界，因此步数上限可用一元或二进制编码。
- **局面计数**。定理 9 表明，在补全得到的可达局面中，统计能在规定步数内复原的局面个数是 $\#\!\cdot\!\mathrm{NP}$ 完全的，统计最短解长度超过步数上限的局面个数是 $\#\!\cdot\!\mathrm{coNP}$ 完全的。两项结论都采用保数归约。无论一个局面有多少种解法，都只计一次。在下述附加限制下，后一项计数问题仍然困难。若已知两个初始局面各自满足步数上限的解，则前一项计数恒为正，因而无法通过保数归约表示零计数。
- **三格编辑**。在补全得到的局面之间，恰好有三格编号不同时连一条边。只保留能在规定步数内复原的局面，所得诱导子图记为 $H_K$。一次编辑改变待复原的局面，用来证明沿途各局面都能在规定步数内复原的移动序列不计入编辑距离。定理 10 至 12 表明，判定两个指定顶点的编辑距离是否至多为二是 NP 完全的。即使补全后总共只有 16 个局面，已知指定的两个局面各自的最短解，且待判距离只能为二或四，结论仍然成立。判定 $H_K$ 是否保持完整编辑图中的所有距离是 $\Pi_2^{\mathrm P}$ 完全的，即使它连通且直径不变。

### 加上哪些限制后仍然困难

归约在给出两个初始局面的同时，还能给出它们各自长度为 $K$ 的最短解。补全得到的局面全部可达，且最短解的长度只可能是 $K$ 或 $K+2$。这些性质由构造保证，判定一般问题时无需另行检查给定解的最优性。

固定整数 $d\ge1$，令全称变量数 $q\ge1$ 随输入规模增长，记 $M=2dq$。两个初始局面相差 $3M$ 格，共有 $2^M$ 种补全结果。其中，最短解长度超过步数上限的局面至多有 $2^q$ 个，也可能一个都没有。均匀随机抽取一个局面，发现反例的概率至多为 $2^{q-M}$。每个反例与两个初始局面都恰好相差 $3dq$ 格，任意两个不同的反例至少相差 $6d$ 格。

在数字华容道的构造中，初始空格就在目标位置，每个数字块到目标位置的曼哈顿距离至多为二。补全得到的每个局面都有唯一的最优首步方向，之后仍可能有多种最短解。在普通 Loopover 的构造中，方阵的边长为奇数。

在这些实例中，完整的编辑图是 $M$ 维超立方体。若 $M\ge4$，则删去超过步数上限的局面后，图的直径仍为 $M$。只有一种情况会使两个保留顶点间的距离增加。它们原来相距两步，且两条最短路上的中间顶点都被删去，此时距离增至四步。这种情况只可能在 $d=1$ 时出现。

### 证明与复核

[数字华容道配套论文](../paper-grid/paper.pdf)第 9 节给出了距离构造。[普通 Loopover 配套论文](../paper-loop/paper.pdf)第 3 节给出了针对一个初始局面的构造。本文通过改变三格的编号来切换一条边的端点，并证明了适用于任意短解的步数下界。

[Lean 复核入口](../check/targets.json)列出了有限对象上的构造和证明。阅读 `uncertain` 组，可先看[如何从短解恢复路径](../formal/SignedExact.lean)、[如何生成移动序列](../formal/TableRoute.lean)和[如何统计超过步数上限的局面](../formal/TableRare.lean)。阅读 `edit` 组，可先看[数字华容道的构造](../slider/GridMiddle.lean)、[编辑距离公式](../slider/EditDistance.lean)和[等距判定](../slider/EditPuzzles.lean)。第 10 节说明了这些证明的范围。将一般计算过程转化为公式、估算位复杂度和推导复杂度分类的论证见正文。

请在仓库根目录或解压后的顶层目录运行以下命令。需要 Python 3.11 或更新版本，最后一条命令还需要 Lean 4.8.0。[验证脚本](../check/lean_verify.py)在新目录中编译，无需 mathlib。

~~~sh
python -B -X utf8 check/editions.py paper-uncertain
python -B -X utf8 check/four_boards.py
python -B -X utf8 check/loop_tables.py
python -B -X utf8 check/lean_verify.py uncertain edit example --lean lean --jobs 1 --report uncertain-check.json
~~~

[双语核对脚本](../check/editions.py)比较两版的标签、交叉引用和引文。[四个局面的复核程序](../check/four_boards.py)通过广度优先搜索复现图 1，还会读取[五阶示例](../check/slide24.json)。[普通 Loopover 复核程序](../check/loop_tables.py)在六个小图上枚举选取编号的方式，求出覆盖顶点所需的最少路径条数，逐步执行相应的移动序列，再与[已有记录](../check/loop_tables.json)比对。这些程序只核验有限个实例。`example` 组还用 Lean 独立复核了三阶示例。其中，[FourPaths](../formal/FourPaths.lean) 核对四个局面的精确距离，[FourBoards](../formal/FourBoards.lean) 证明补全结果恰好只有这四种。

[英文源稿](paper.tex)和[中文源稿](paper-zh.tex)共用[参考文献](references.bib)。Tectonic 和指定版本的 JMLR 样式文件见 [BUILD.md](BUILD.md)。中文排版还需 SimSun、SimHei 和 KaiTi。
