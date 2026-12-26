# Puzzle distances and the cost of proving optimality
# 数字华容道与 Loopover 的最短解有多难求？

[English](#english) · [中文](#中文) · [Papers / 论文](#papers) · [Research report / 研究报告](研究报告.md) · [Proofs / 证明索引](PROOFS.md)

> **Independent preprints · [Research status and disclaimer](DISCLAIMER.md#english)**  
> AI systems contributed to this research. It has not undergone external peer review. Lean checked the formal proofs in this release. The papers also contain arguments that require human review.
>
> **独立预印本 · [研究说明与免责声明](DISCLAIMER.md#中文)**  
> 本研究有人工智能系统参与，尚未经过外部同行评审。本版收录的形式化证明均已通过 Lean 核验。论文还包含需要人工审读的论证。

**Can every start be solved within the limit?** Given one board, deciding whether the move limit suffices is NP-complete. Given a legal solution, deciding whether it is shortest is coNP-complete. When the input contains only the side length in unary and the limit in binary, the threshold for the worst distance belongs to Π₂ᴾ. Proving NP-hardness for this last problem under polynomial-time many-one reductions would prove P = NP.

**多少步才能保证所有可解局面都能复原？** 给定一个初始局面，判断能否在限额内复原是 NP 完全问题。判断给定的合法解是否最短是 coNP 完全问题。如果只给一元边长和二进制步数上限，判断这个上限是否对全体可解局面都够用，属于 Π₂ᴾ。若能在多项式时间多对一归约下证明最后这道题是 NP 困难的，就能推出 P＝NP。

- **Independent checks / 独立核对**　[16 vs 14 / 检查这 135 段](check/segments.py) · [Two tables / 两张编号表](check/four_boards.py) · [65-move replay / 逐步查看 65 步解法](check/replay.html)

Open [the replay](check/replay.html) locally after downloading the repository. 下载后可在浏览器中离线打开[逐步演示](check/replay.html)。

## English

### How the input changes the question

We study square boards of growing side length. A sliding move exchanges a numbered tile with the neighboring blank. In ordinary Loopover a move rotates one whole row or column by one cell. Both targets are in row-major order. The sliding blank ends at bottom right. The side alone fixes the goal in both models.

| Input | Question | Result for both puzzles |
|---|---|---|
| One board and a budget | Does some solution fit? | NP-complete |
| One board and a legal solution | Is it shortest? | coNP-complete, even with every proper segment shortest and the possible saving limited to two moves |
| One board and a number | Is the exact distance equal to it? | DP-complete |
| One board and a proposed first move | Can a shortest solution start that way? | Θ₂ᴾ-complete |
| Two label tables and a budget | Does every reachable completion fit? | Π₂ᴾ-complete, even with optimal solutions supplied for both tables |
| A unary side and a binary budget | Does every reachable board fit? | In Π₂ᴾ and P with logarithmic advice. A classification as NP-hard under polynomial-time many-one reductions would imply P = NP |

**The last two rows have different inputs.** In row five, a completion chooses one of the two labels printed at each cell and uses each label once. Both given tables can be optimal at the budget while other completions require two extra moves. In row six, the input contains no tables. For each side the answer switches only once as the budget rises. A hypothetical polynomial-time many-one reduction from SAT to this threshold would let us prune candidates without asking the puzzle oracle.

For each puzzle we leave open whether a uniform deterministic algorithm can compute the exact maximum in time polynomial in the side length. If both numbers are binary, the board can be exponentially large in the input length. The upper bound is then the second universal level of single-exponential time, Π₂E. A single fixed side length such as five gives one finite maximum. We do not determine its numerical value.

For each game, a proof excluding every deterministic algorithm polynomial in the side length for the exact maximum would imply P ≠ NP. If P = NP, the polynomial hierarchy collapses to P and binary search recovers the maximum from the threshold test. The reverse implication is open. For a fixed side, discovering and justifying the answer is a different task from returning a known constant.

### How the results build on earlier work

The bounded-distance problem for sliding tiles has a classical NP-completeness proof. The [sliding paper](paper-grid/paper.pdf) builds an exact cost construction to study the stronger promises above. The [Loopover paper](paper-loop/paper.pdf) encodes the minimum number of vertex-disjoint paths covering a graph in the exact distance of a unit-shift puzzle. The [two-table paper](paper-uncertain/paper.pdf) uses only choices among triples of cells, with every completion solvable. The papers identify earlier bounds and what the constructions add. They share lemmas and are part of one project.

The [search paper](manuscript/paper.pdf) gives exponentially many distinct expansions with a two-move Manhattan error for the A\* and IDA\* rules it defines. Other papers treat richer heuristics, local search, counting and near-optimal routing. A lower bound for a specific solver does not settle the time needed by every algorithm.

For the [sliding approximation algorithm](paper-transport/paper.pdf), let M be the Manhattan sum, d the true minimum and L the constructed length. For every solvable input, M ≤ d ≤ L ≤ M + O(n²√n). The gap d − M measures the error in the estimate. The algorithm’s own excess is L − d. Its relative excess tends to zero on positions requiring order n³ moves. This guarantee does not improve the numerical upper bound for the 24-puzzle.

## 中文

### 知道初始排列和只知道边长，能回答的问题有什么不同？

我们研究两种游戏，都允许方格的边长增大。数字华容道每步把与空格相邻的一个数字块移入空格，限上下左右四个方向。普通 Loopover 每步把一整行或一整列循环移动一格。两者的目标都是按行排好数字，数字华容道的空格最后留在右下角。

| 给定的信息 | 要判断的问题 | 对两种游戏都成立的结论 |
|---|---|---|
| 初始局面和步数上限 K | 能否在 K 步内复原？ | NP 完全 |
| 初始局面和一份合法解法 | 这份解法是最短的吗？ | coNP 完全。即使每个短于全程的连续片段都已最短，且全程最多只能省两步，结论仍成立 |
| 初始局面和整数 K | 最少步数恰好等于 K 吗？ | DP 完全 |
| 初始局面和指定的第一步 | 有没有最短解以这一步开头？ | Θ₂ᴾ 完全 |
| 两张编号表和步数上限 K | 符合两张表限制的所有可解局面，都能在 K 步内复原吗？ | Π₂ᴾ 完全。即使同时给出两张表各自的最短解，结论仍成立 |
| 一元表示的边长和二进制表示的 K | 这个大小的所有可解局面，都能在 K 步内复原吗？ | 属于 Π₂ᴾ。给定对数长度的建议串，可以在多项式时间内判定。若在多项式时间多对一归约下达到 NP 困难，就会推出 P = NP |

**为什么最后两行差别这么大？** 倒数第二行给了两张编号表。每格都可以从两张表的对应位置选一个编号，每个编号恰好用一次。即使两张表各自都恰好需要 K 步，重新组合后也可能需要 K+2 步。最后一行只给出边长和步数，问的是固定目标下的上帝之数是否小于或等于 K。对每个边长，随着 K 增大，答案只会变化一次。因此，若存在从 SAT 到这道阈值判定题的多项式时间多对一归约，就能在求解 SAT 时不断排除多余的候选，整个过程中不用算出任何一个上帝之数。

对于这两种游戏，给定边长 n，能否用统一的确定性算法在 n 的多项式时间内精确求出上帝之数，本文未能解决。上表中用 n 个符号写出边长 n，叫作一元表示。若边长和 K 都用二进制表示，格子数可能随输入长度呈指数增长。我们为这种写法证明的上界是 Π₂E。固定为五阶后，上帝之数是一个确定的整数。本项目没有求出它的数值。

两种游戏各自都有一条反向的推论。若能无条件证明没有任何确定性算法能用边长 n 的多项式时间求出精确值，就证明了 P≠NP。因为 P＝NP 时，多项式层级会降至 P，用二分查找就能从阈值判定得到精确值。反过来，仅由 P≠NP 能否排除这样的算法，仍然未知。

### 这些结果与前人的工作有什么关系？

给定数字华容道的初始局面，问能否在规定步数内复原，这个问题的 NP 完全性是经典结果。[数字华容道篇](paper-grid/paper-zh.pdf)将可满足公式的满足赋值最小代价精确编码到所构造局面的最短距离中，证明即使对给定解法加上表中的限制，判断它是否最短依然困难。[Loopover 篇](paper-loop/paper-zh.pdf)给出一个距离公式，从最少复原步数就能读出一张图的最小路径覆盖数。[两张编号表篇](paper-uncertain/paper-zh.pdf)只用三个格子表示一次独立选择，并保证所有符合要求的排列都可解。各篇说明了前人结果与本项目的关系，部分证明共用。

[搜索篇](manuscript/paper-zh.pdf)给出一类数字华容道的初始局面。把每个数字块到目标位置的横向和纵向距离全部加起来，结果恰好比最少步数小 2。即使估计得这么准，按文中规则运行的 A\* 和 IDA\* 仍须检查指数多个不同局面。这个下界只针对规定的搜索方法。其余各篇研究更强的步数估计、局部搜索、最短解的数量，以及怎样构造接近最短的解法。

[数字华容道的近似算法](paper-transport/paper-zh.pdf)对每个可解局面保证 M ≤ d ≤ L ≤ M + O(n²√n)。M 为各数字块到目标的曼哈顿距离之和，d 为真正的最少步数，L 为构造出的解的长度。d − M 是估计少算的部分，L − d 才是算法多走的部分。对于确实需要立方量级步数的局面，多走的比例趋于零。这项保证没有改进 24p 的已知数值上界。

<a id="papers"></a>

## Papers · 11 篇研究稿

Each row contains the same study in two languages. 每行是一篇论文的中英文版本。第 1 至第 4 篇直接讨论复杂度分类。

| # | Topic · 主题 | English | 中文 | Verification · 复核 |
|---|---|---|---|---|
| 1 | Worst distance with only a size and a budget · 只给边长和步数，怎样判断上帝之数的范围 | [EN](paper-size/paper.pdf) | [中文](paper-size/paper-zh.pdf) | [Notes · 说明](paper-size/README.md) |
| 2 | Optimal moves in sliding tiles · 数字华容道的最短解与最优性判定 | [EN](paper-grid/paper.pdf) | [中文](paper-grid/paper-zh.pdf) | [Notes · 说明](paper-grid/README.md) |
| 3 | Optimal moves in Loopover · 普通 Loopover 的精确距离 | [EN](paper-loop/paper.pdf) | [中文](paper-loop/paper-zh.pdf) | [Notes · 说明](paper-loop/README.md) |
| 4 | Worst completions of two tables · 两张编号表允许的最难局面 | [EN](paper-uncertain/paper.pdf) | [中文](paper-uncertain/paper-zh.pdf) | [Notes · 说明](paper-uncertain/README.md) |
| 5 | Exponential search with a two-move error · 只低估两步，搜索量为何仍会指数增长 | [EN](manuscript/paper.pdf) | [中文](manuscript/paper-zh.pdf) | [Notes · 说明](manuscript/README.md) |
| 6 | Pattern databases and price information · 模式数据库能利用哪些信息 | [EN](paper-pdb/paper.pdf) | [中文](paper-pdb/paper-zh.pdf) | [Notes · 说明](paper-pdb/README.md) |
| 7 | Reaching the Manhattan bound · 最少步数能否达到曼哈顿下界 | [EN](paper-excess/paper.pdf) | [中文](paper-excess/paper-zh.pdf) | [Notes · 说明](paper-excess/README.md) |
| 8 | A majority of shortest solutions · 经过指定边的最短解是否过半 | [EN](paper-passage/paper.pdf) | [中文](paper-passage/paper-zh.pdf) | [Notes · 说明](paper-passage/README.md) |
| 9 | Local minima and escape costs · 局部极小值与逃离代价 | [EN](paper-basin/paper.pdf) | [中文](paper-basin/paper-zh.pdf) | [Notes · 说明](paper-basin/README.md) |
| 10 | Temperature and random search · 温度选择与随机搜索 | [EN](paper-temperature/paper.pdf) | [中文](paper-temperature/paper-zh.pdf) | [Notes · 说明](paper-temperature/README.md) |
| 11 | Routes with small additive error · 近似解、平均代价与尾部概率 | [EN](paper-transport/paper.pdf) | [中文](paper-transport/paper-zh.pdf) | [Notes · 说明](paper-transport/README.md) |

## Reproduce · 复核

**11 studies, 22 paper PDFs.** All 1,966 Lean source files have successful build records. The two tables of axiom dependencies cover 18,911 explicit theorem declarations including intermediate steps. [Scope and limitations](DISCLAIMER.md) · [Main table](checks/theorems.tsv) · [Supplementary table](checks/supplements.tsv)

**11 篇研究稿，各有英中两版。** 1,966 份 Lean 源文件均有通过编译的记录。两张公理表合计覆盖 18,911 条显式定理声明，包含中间引理和自动生成的分情况证明。不能按声明条数计算独立成果。

If you use elan, run `elan which lean` in the extracted root and pass that executable's absolute path with `--lean` to each Lean check below. The build runs in temporary directories outside the project. Use the same compiler there.

使用 elan 时，在项目根目录执行 `elan which lean`，把返回的编译器绝对路径用 `--lean` 传给下面各条 Lean 检查命令，确保在临时目录中也使用指定版本。

From the extracted root directory, use Python 3.11 or later with no third-party libraries for the first two commands. The first checks saved verification records and small examples. The second adds more checks. Neither one invokes Lean.

在解压后的顶层目录用 Python 3.11 或更新版本执行。前两条命令只用标准库，核对留存记录与例子。第二条包含第一条的检查。重新验证定理请用下面的 Lean 命令。

~~~sh
python -B -X utf8 check/quick.py
python -B -X utf8 check/quick.py --full
~~~

Use Lean 4.8.0 with its bundled Init library. The first command below checks the four-board example. The second rebuilds the main proof set in a fresh directory. For a local compiler add `--lean PATH`. The build needs no project cache or mathlib. Reduce the job count to limit memory use.

使用 Lean 4.8.0 和随附的 Init。第一条核验三阶数字华容道中两张编号表允许的四种排列，第二条在全新目录中复编主体证明。可加 `--lean 路径` 指定程序，或调低并发数以节省内存。复核范围、文献依赖和机器验证之外的论证见[证明索引](PROOFS.md)。

~~~sh
python -B -X utf8 check/lean_verify.py example
python -B -X utf8 check/lean_verify.py --jobs 5 --report rerun.json
~~~

For a full rebuild that also prints the axiom dependencies of all 18,716 explicit theorem declarations in the main set, use the following command in place of the last one. The [table](checks/theorems.tsv) gives the file, line, visibility, Lean name and axioms of each theorem, including internal lemmas and generated cases.

若要在完整复编时逐条核对主体的 18,716 条显式定理和引理的公理依赖，用下面一条替代上面的最后一条即可。[逐项公理表](checks/theorems.tsv)列出每项的文件、行号、可见性、Lean 名称和公理。

~~~sh
python -B -X utf8 check/theorems.py --jobs 5 --report all.json
~~~

[Proof index / 证明索引](PROOFS.md) · [Formal statements / 654 项正式声明](STATEMENTS.md) · [Targets / 全部检查目标](check/targets.json) · [Verification report / 复核说明](复核记录.md) · [Checksums / 文件指纹](MANIFEST.sha256)

Each paper includes a BUILD.md for the pinned official JMLR style and Tectonic. The original style file and fonts are external inputs.

各稿目录的 BUILD.md 说明怎样取得指定版本的 JMLR 官方样式和使用 Tectonic 复编。样式文件和字体另行取得。

## A closer check of the size-only argument · 上帝之数归约的补充核验

How much work goes into **constructing** the question? An explicit decision procedure checks all $2^v$ assignments of a circuit with $v$ input variables, then writes at most 71 symbols. The short output gives no guarantee that the conversion was fast. Conversely, if a correct polynomial-time conversion were available, the pruning procedure would produce a satisfying assignment whenever one exists, without asking for any God’s number. [The supplement](transfer-audit/README.md) records every call to the conversion procedure and adds the individual charges to the internal work.

**把原题转换成上帝之数的判断题，本身要花多少时间？** 有个很直接的办法，先试完 $2^v$ 种真假组合，再写出一道答案相同的题，最多只用 71 个符号。可见，输出很短也可能算得很慢。反过来，假如真有一种快速且正确的转换方法，只用这种转换方法和前面的删减算法，就能在有解时找出满足条件的赋值，全程都不用知道上帝之数。[补充证明](transfer-audit/README.md)记录了每次调用转换程序时送进去的电路，也把每次调用的费用计入总量。

The main audit above covers 1,940 modules and 18,716 explicit theorems. The command below checks [one more module](transfer-audit/TransferAudit.lean) containing 16 additional theorems. Its 55 dependencies have already been counted in the main audit.

上面的主体复核覆盖 1,940 个模块、18,716 条显式定理与引理。下面的命令单独核对[新增的一份文件](transfer-audit/TransferAudit.lean)中的 16 条定理和引理，复用的 55 个模块都已计入主体。这个补充没有增加论文篇数。

~~~sh
python -B -X utf8 transfer-audit/verify.py --jobs 4
~~~

## Distance certificates · 最坏距离的补充证明

The [distance supplement](size-floor/README.md) proves the K + 1 test, a lower bound above n³ on the worst-case sliding distance for every side n ≥ 3, and a limitation of two-stage methods. If every solvable start must reach a fixed set of complete positions in at most r moves, a 24-puzzle set at r = 20 needs at least 70,418,441,877,266,164 distinct positions. A five-by-five Loopover set at r = 10 needs at least 13,110,813,825,076. These bounds count positions across all starts. A single argument could cover many of them simultaneously. We have not ruled out a formula or an efficient algorithm that uses only the side length.

[最坏距离的补充证明](size-floor/README.md)给出 K + 1 步判据，证明每个 n ≥ 3 的数字华容道都存在最少步数超过 n³ 的局面，还量化了一类方法的限制。事先选定一组完整局面，要求所有可解起点都能在 r 步以内进入这一组。对 24p，r = 20 时至少需要 70,418,441,877,266,164 个不同局面。对五阶普通 Loopover，r = 10 时至少需要 13,110,813,825,076 个。这里计数的是所有起点合起来涉及的不同局面。一条数学规律可能同时处理大量局面。这些下界没有排除仅凭边长就能精确求值的简洁公式或高效算法。

~~~sh
python -B -X utf8 size-floor/counts.py
python -B -X utf8 size-floor/verify.py --jobs 4 --report distance.json
~~~

The first command checks the arithmetic with the Python standard library. The second checks 23 additional modules with 61 shared dependencies and compares 55 selected declarations.

第一条命令只用 Python 标准库复算四个数值。第二条重编 23 个新增模块和 61 个共用模块，比对 55 项指定声明。

## Routes from all starts · 任意选路后的中间局面

Choose a route separately for each solvable start. Record the position after 20 moves for the 24-puzzle or 10 for five-by-five Loopover, stopping at the goal if reached earlier. Even if the records are collected only afterwards, the same two lower bounds above hold. The [third supplement](exact-size/README.md) also gives a conditional test using short candidate lists. It adds two Lean files with 14 explicit theorems, including two private lemmas.

给每个可解起点分别选路，24p 走过 20 步后、普通五阶 Loopover 走过 10 步后记录所处局面。提前复原的记下目标。即使事后才统计，仍须有上面所列数量的不同局面。[第三份补充](exact-size/README.md)还给出了一个带前提的候选集合判据。新增两份 Lean 源文件，共 14 条显式定理和引理，其中两条为私有引理。

~~~sh
python -B -X utf8 exact-size/check.py
python -B -X utf8 exact-size/verify.py --jobs 4
python -B -X utf8 check/supplements.py --jobs 4
~~~

The last command rebuilds the three supplements together and compares all 195 supplementary theorem entries against the saved table. For a complete theorem-by-theorem rebuild, run both `check/theorems.py` and `check/supplements.py`. The examples, PDF checks and external dependencies have separate checks.

最后一条合并复编三份补充，逐项比对补充公理表的 195 条记录。若要从源码检查全部显式定理，请运行主体的 `check/theorems.py` 和这里的 `check/supplements.py`。示例、文档和外部依赖另行核验。

<a id="licenses"></a>

## Citation and licenses · 引用与许可

Cite the relevant title, the revision or file checksum, the year and the source of the copy used. Original code, including Lean proofs, is covered by the [MIT license](LICENSE). The manuscript helpers retain their template licenses. Original text, illustrations, preprints and documentation are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the work, link the license and identify changes. Cited works, fonts, styles and other third-party tools retain their own terms. The preprints carry no claim of submission, acceptance or endorsement.

建议注明所用篇名、版本或文件指纹、年份及副本来源。原创代码和 Lean 证明采用 [MIT 许可](LICENSE)，排版工具保留相应模板许可。原创文字、插图、预印本及说明文档采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，复用时请署明来源、链接许可、注明改动。被引作品、字体、样式和其他外来工具保留各自条款。这些独立预印本不代表任何期刊的接收或认可。
