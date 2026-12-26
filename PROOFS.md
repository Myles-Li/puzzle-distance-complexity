# Proof map · 证明索引

[Read me · 首页](README.md) · [All 654 signatures · 654 项正式声明](STATEMENTS.md) · [All roots and selected declarations · 入口及选定声明](check/targets.json) · [Rebuild script · 复编工具](check/lean_verify.py)

The target groups below describe the main proof set. The [reduction-cost audit](transfer-audit/README.md) and [distance certificates](size-floor/README.md) each have a separate list of checks and an independent rebuild command. For the endpoint criterion see `Coverage.tilesBeyond` and `Coverage.loopsBeyond`. For the half-turn see `SizeFloor.strictCube` and `SizeFloor.majorPlusTwo`. For distinct members of a fixed covering set see `Coverage.tilesSet` and `Coverage.loopsSet`.

下文的 36 组目标限于主体。另见[归约成本补充](transfer-audit/README.md)和[最坏距离补充](size-floor/README.md)。两份补充各有单独的声明清单、复编命令和回执。第二份还附[独立算术复核](size-floor/counts.py)。

## Release inventory · 整包核验范围

[Third supplement / 选路与候选集](exact-size/README.md) · [Limits of the claims / 研究说明与免责声明](DISCLAIMER.md)

| Sources · 来源 | Additional Lean files · 新增文件 | Explicit theorem declarations · 显式定理声明 |
|---|---:|---:|
| [Main / 主体](checks/theorems.tsv) | 1,940 | 18,716 |
| [Reduction costs / 归约费用](transfer-audit/README.md) | 1 | 16 |
| [Distance certificates / 最坏距离](size-floor/README.md) | 23 | 165 |
| [Routes and candidate sets / 选路与候选集](exact-size/README.md) | 2 | 14 |
| **Total / 合计** | **1,966** | **18,911** |

Run `python -B -X utf8 check/supplements.py --jobs 4` for the additional 195 declarations in the [supplementary table](checks/supplements.tsv). This checks 112 source files, of which 86 also occur in the main set. The supplementary build resolves `Reach` to `size-floor/Reach.lean`. The main build resolves it to `landscape/Reach.lean`. The two independent builds count source paths, with shared files counted once.

请分别运行主体的 `check/theorems.py` 和补充的 `check/supplements.py`。后者核对[补充公理表](checks/supplements.tsv)中全部 195 条声明，包含 95 条私有引理。它复编 112 份源文件，其中 86 份与主体共用。两次构建分开处理不同目录的同名文件 `Reach.lean`。统计按源文件路径去重。

## What the checker establishes

The project uses Lean 4.8.0, commit df668f00e6c0, and its Init library. The verifier copies only the recursively required source files into a fresh temporary directory. It uses a private import path and trust level zero. The list of permitted axiom dependencies is `propext`, `Quot.sound` and `Classical.choice`. The checker also rejects unfinished proof commands and calls to native proof-by-evaluation.

The 36 target groups together contain **1,940 distinct source modules** and **654 distinct selected declarations**. These are counts of files and named checks, with overlap removed. A declaration may be an internal lemma or one statement combining numerous claims. The [printout](STATEMENTS.md) shows the hypotheses that Lean actually read. The complete build prints all selected types again and compares the text. Three separate command-line replay programs each define their own `main`. They are built individually and excluded from the common import module.

### What still requires a reader

The Lean statements specify the puzzle transformations, move semantics, discrete counts, inequalities and explicit computational models indicated below. The papers supply the surrounding complexity theory, including the choice of complete source languages, general machine encodings, the passage from record counts to bit complexity and uses of published circuit lower bounds. A theorem about a witness generator under a reduction hypothesis does not establish that such a reduction exists. In the temperature paper the finite checks and the passage to real probabilities are distinguished in Section 7. In the routing paper, polynomial time for generating plans and slides is argued separately from the verified slide budget.

The standalone proof set does not import the external mathlib development for [nested star routing](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean#L372-L384). We [rebuilt and replayed its 56 project modules](checks/external-pair-check-en.md) separately using Lean 4.33.1 and official cached dependencies. The extra attempt at a full fresh replay including all imported libraries timed out without a verdict. The finer distance estimate there is used by the [size paper](paper-size/README.md) for two claims when 1/2 ≤ η < 1, the promise circuit upper bound and the matching projection length lower bound. The quadratic projection and the exact constant-depth circuit exclusion for the sliding puzzle use the local distance estimate. The unary-side pruning argument needs only the common-cutoff structure.

## 怎样读这些证明

本项目使用 Lean 4.8.0 和自带的 Init 库。复编时只把需要的源文件复制到临时目录，另设导入路径，信任级别设为零。核对公理时只允许命题外延、商类型健全性和经典选择。36 组复核目标去重后共有 **1,940 个源模块、654 项选定声明**。一个声明可以只是一条引理，也可以同时表达多项结论。[声明表](STATEMENTS.md)列出 Lean 实际读到的前提和结论，完整复编时会重新读出并逐项比对。另有三个数据导出程序各自定义了同名入口，因此分别编译。

在下表中找到感兴趣的问题，把左栏的组名加到复编命令末尾。阅读源码时，先看 `theorem` 的条件和结论，尤其注意边长范围、有没有给出初始局面、量词先后顺序和额外假设。复杂度类的完整定义、通用图灵机编码、运行时间估计以及引用的外部定理，请查阅论文。温度篇第 7 节解释了怎样由有限计数推出实数概率结论。近似解篇分别论证了复原所需的步数与生成这些步骤的运行时间。

[边长与上帝之数篇](paper-size/README.md)中有两项结论在 1/2 ≤ η < 1 的范围内用到了上文链接的外部距离估计，分别是带承诺条件的电路上界和与之相配的投影长度下界。我们在独立环境中用 Lean 4.33.1 和官方缓存重新编译并逐个重放了外部项目的 56 个模块。[外部复核说明](checks/external-pair-check.md)和[核验数据](checks/external-pair-evidence.json)记载了过程。另一项试验尝试从空环境开始，把导入库也一起重放，因超时未得到结论。二次长度投影以及二进制编码下排除特定常深电路的结果使用本项目的距离界。对一元边长的归约论证只需要每个边长有一个分界点。

## Every explicit theorem · 源码中每条定理的公理依赖

The [expanded audit](check/theorems.py) covers 18,700 public and 16 private `theorem` declarations. For private names, the checker appends queries to a fresh copy of each of the six affected source files. See the [line-by-line results](checks/theorems.tsv). A dash means that Lean reports no axiom dependencies. This inventory includes 2,049 generated statements in [TinyCensus](reduction/TinyCensus.lean). Some selected declarations above are definitions, so the two lists serve different purposes.

[扩展核对程序](check/theorems.py)检查 18,700 条公开定理及 16 条私有引理。私有引理只在原文件内可见，程序另取对应六份源文件的副本，在末尾加上公理查询后单独编译。[逐项公理表](checks/theorems.tsv)附有源码位置。最后一栏的短横线表示 Lean 没有报告任何公理依赖。它包括 [TinyCensus](reduction/TinyCensus.lean) 自动生成的 2,049 条有限计算证明。前面的正式声明表还选录了一些定义，两个表的范围有所不同。

~~~sh
python -B -X utf8 check/theorems.py --receipts
python -B -X utf8 check/theorems.py --jobs 5 --report all.json
~~~

## Where to start · 按研究问题复核

| Target groups · 组名 | Statement · 复核问题 | Selected sources · 代表入口 |
|---|---|---|
| `size` | Fixed goals, advice and consequences of reductions · 固定目标、建议串长度和归约后果 | [PuzzleSizes](audit/PuzzleSizes.lean) · [PuzzleTransfer](audit/PuzzleTransfer.lean) · [AdviceFull](audit/AdviceFull.lean) · [QueryUnary](audit/QueryUnary.lean) |
| `gateword aligned` | Actual binary strings for the two quantified words · 两个量词所用的定长位串 | [GateWordFinal](models/GateWordFinal.lean) · [GateWordAligned](audit/GateWordAligned.lean) |
| `square` | Compact sliding inputs and quadratic-length projections · 二进制边长与二次长度投影 | [SqActual](audit/SqActual.lean) · [SqLower](audit/SqLower.lean) |
| `grid` | Drawing a board, decoding arbitrary short solutions, first moves and optimality · 构造初始局面、从短解还原选择、指定首步和最优性判定 | [GridRealOpt](slider/GridRealOpt.lean) · [GridTransfer](reduction/GridTransfer.lean) · [TileMeasured](models/TileMeasured.lean) |
| `torus` | Path covers, exact distance and optimal words · 路径覆盖、距离等式、最短词 | [LoopTranslation](loop/LoopTranslation.lean) · [LoopCountPacked](loop/LoopCountPacked.lean) · [LoopGap](loop/LoopGap.lean) |
| `uncertain edit` | Worst completions, counts and the three-cell edit graph · 最坏补全、计数与三格编辑图 | [TableRoute](formal/TableRoute.lean) · [TableRare](formal/TableRare.lean) · [EditPuzzles](slider/EditPuzzles.lean) · [LoopQCompose](diameter/LoopQCompose.lean) |
| `example` | All four completions of a 3×3 instance, their shortest lengths and the cutoff 14 · 三阶的四种排列与最坏情况下的步数 | [FourCheck](formal/FourCheck.lean) · [FourPaths](formal/FourPaths.lean) · [FourBoards](formal/FourBoards.lean) |
| `five` | A 16-move solution with all proper segments optimal, distance 14 · 每段都最短，全程却多两步 | [FiveCore](formal/FiveCore.lean) · [Five.witness](formal/Five.lean) |
| `geodesic gap` | Exponential expansions and a two-move error, search models and ties · 两步误差、指数级展开量与同分时的处理顺序 | [GeoJoint](formal/GeoJoint.lean) · [GeoForced](formal/GeoForced.lean) · [MDAll](audit/MDAll.lean) · [Tiny24](reduction/Tiny24.lean) |
| `fivecounts` | The 65-move example, 45,584 boards and 99,980 prefix words · 24p 的不同局面与移动序列计数 | [TinyTotal](reduction/TinyTotal.lean) · [TinyCensus](reduction/TinyCensus.lean) |
| `pattern` | Limits of pattern prices and the effect of boundary information · 模式计价与边界信息 | [PayerClaims](certificate/PayerClaims.lean) · [RosterResult](certificate/RosterResult.lean) |
| `manhattan excess` | Attaining the Manhattan bound and the witness bijection · 下界能否达到及一一对应 | [MDFinal](formal/MDFinal.lean) · [ExcessChecks](models/ExcessChecks.lean) |
| `stair mdcount mdarray` | Relative budgets, counting and explicit encodings · 相对步数上限、计数与显式编码 | [MDVVerifier](reduction/MDVVerifier.lean) · [MDBReadBack](reduction/MDBReadBack.lean) |
| `replays` | Example circuits, export programs and estimates · 有限例子、导出程序与估计 | [MDFExamples](loop/MDFExamples.lean) · [MDFAnswerTests](loop/MDFAnswerTests.lean) |
| `passage` | Majority through a fixed edge · 过半最短解经过指定边 | [MDBUnrestricted](reduction/MDBUnrestricted.lean) · [MDTwinMargin](reduction/MDTwinMargin.lean) |
| `basin` | Exact exit cost, local minima and optimal path counts · 逃逸代价与最短路计数 | [TinyResult](landscape/TinyResult.lean) · [TinySolutions](landscape/TinySolutions.lean) |
| `temperature` | Finite-time bounds with temperature chosen after seeing the board · 根据初始局面选择温度时，限时复原的概率上界 | [HeatResetReal](landscape/HeatResetReal.lean) · [RiseMenu](formal/RiseMenu.lean) |
| `transport freight` | Physical exchanges and worst-case additive error · 局部交换与每个局面的加性误差界 | [LocalTransport](formal/LocalTransport.lean) · [FreightFinal](models/FreightFinal.lean) |
| `average spread tail` | Mean excess, concentration and variance · 平均余量、集中与方差 | [MeanMain](sparse/MeanMain.lean) · [CrossMain](sparse/CrossMain.lean) · [AvgStats](audit/AvgStats.lean) · [AvgLimit](audit/AvgLimit.lean) |
| `steer` | Near-board selection, physical routing and exact dynamic programming · 选择相近的排列、移动数字块与精确计数 | [SteerMass](formal/SteerMass.lean) · [SteerResult](formal/SteerResult.lean) · [SteerCount](formal/SteerCount.lean) · [SteerExec](formal/SteerExec.lean) |
| `search relative` | Further search constructions · 其他搜索构造 | [StrongScore](landscape/StrongScore.lean) · [LoomResultFull](formal/LoomResultFull.lean) |
| `loop loopdiam slider layout compiled` | Supporting witnesses, encodings and bounds · 辅助见证、编码及界 | [RectDiameter](audit/RectDiameter.lean) · [SliderReduction](diameter/SliderReduction.lean) · [TileSAT](models/TileSAT.lean) |

## Rebuild options · 三种复验方式

Run these in the directory containing `check`. Start with the verification records, then recheck the two small examples in Lean, then reproduce all main targets. The final command can take substantially longer than the first two. To check one line of the table, put its target names after the filename.

请在包含 `check` 子目录的顶层目录执行。第一条命令核对文件与留存记录。第二条从源码核验两个例子，包括三阶的四种排列和 24p 的 14 步、16 步解法。第三条复编主体全部证明，耗时会明显更长。也可只填写感兴趣的组名。

~~~sh
python -B -X utf8 check/quick.py --receipts
python -B -X utf8 check/lean_verify.py example five
python -B -X utf8 check/lean_verify.py --jobs 5 --report rerun.json
~~~

The reference records contain file names, SHA-256 values, imports and the exact list of permitted principles actually used by each selected statement. A successful local run creates a fresh report. The `printed` field in a new report also records the axiom checks requested within individual source modules. A saved report alone is evidence of an earlier run. Compiling the proof source lets the kernel check it again.

记录中列出文件路径、SHA-256、直接依赖和选定声明实际用到的公理。[合并复编记录](checks/joint.json)的 `printed` 字段还列出各模块在源码中要求检查的声明。比对记录可以核对版本。运行复编命令，才能让内核重新检查证明。

| Record · 对应记录 | Groups · 组数 | Modules · 模块 | Selected names · 指定声明 |
|---|---:|---:|---:|
| [Main set · 主体](checks/unified1.json) | 25 | 1,888 | 548 |
| [Deterministic routing · 条件计数与运输](checks/steer1.json) | 1 | 298 | 48 |
| [Four boards · 四种排列](checks/example1.json) | 1 | 59 | 9 |
| [Replay sources · 导出实例](checks/replay1.json) | 1 | 338 | 14 |
| [Supporting results · 补充结果](checks/auxiliary1.json) | 8 | 470 | 44 |
| [**Union · 合并去重**](checks/joint.json) | **36** | **1,940** | **654** |

The reference records overlap. Module counts and statement counts should be deduplicated separately. A few source files use the same base name in different research directories. The verification script resolves them by the explicit `PREFER` map and records their full relative paths. Two warnings refer to unused local variables in `SnakeRepeat` and `sparse.CrossCoverage`.

这些分组共享大量底层引理，模块和声明都要分别去重。少量同名源码按复编工具的 `PREFER` 表选择，具体相对路径已写入记录。两个警告分别来自 `SnakeRepeat` 和 `sparse.CrossCoverage` 的未使用局部变量。

## Reading the examples · 读懂三个例子

1. [Four completions](check/four_boards.py) compares a breadth-first enumeration with the two printed arrays. [FourCheck](formal/FourCheck.lean) uses the physical slide rule and proves the soundness of every cut made by the short-route test. [FourBoards](formal/FourBoards.lean) proves that no fifth completion is possible.
2. [Proper segments](check/segments.py) meets two distance balls at an intermediate state. [Five](formal/Five.lean) uses a different geometric proof of the same 14-versus-16 phenomenon.
3. [65 moves](check/slide24.py) reconstructs the shortest-length certificate and counts the strictly cheaper prefixes. [TinyTotal](reduction/TinyTotal.lean) proves the two totals. Individual bars of the histogram are separately enumerated.

1. 两张三阶编号表只允许四种排列。程序用广度优先搜索核对它们的最少复原步数。Lean 证明了对较短解法的检查不会漏掉任何可能性，也排除了第五种排列。
2. 对同一道 24p，程序分别从每一段的起点和终点向外搜索，看两边能以多小的步数相遇。Lean 另用几何论证，证明 16 步解法中的 135 个非空真连续片段都已最短，而全程只需 14 步。
3. 另一道 24p 最少需要 65 步。Lean 核验了两项总数，按不同局面计有 45,584 个，按到达这些局面的不同移动序列计有 99,980 种。直方图中每层的数字另由独立程序枚举。
