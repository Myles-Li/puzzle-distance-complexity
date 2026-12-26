# Optimal Moves and Worst Completions in the Sliding-Tile Puzzle

# 数字华容道的最短解与最坏补全

[English PDF](paper.pdf) · [中文 PDF](paper-zh.pdf) · [English TeX](paper.tex) · [中文 TeX](paper-zh.tex) · [References / 参考文献](references.bib)

## English

### What is given?

The board is a variable-size square with one blank. Each slide exchanges the blank with one adjacent tile. The goal is row-major order with the blank at the bottom right. A supplied solution is an explicit sequence of slides.

| Input and question | Result |
|---|---|
| One board and a budget. Is there a solution within budget? | NP-complete, a classical result |
| A board and a legal solution. Is this solution shortest? | coNP-complete even if every proper contiguous segment is shortest and the only possible improvement saves two slides |
| A board and a length. Is this the exact distance? | DP-complete |
| A board and a proposed first slide. Does any shortest solution start with that slide? | Θ₂ᴾ-complete |
| Two label tables and a budget. Can every reachable completion be solved within budget? | Π₂ᴾ-complete even when all completions are solvable and at most two distinct distances occur |

A completion chooses one listed label per cell and uses every label exactly once. The two tables are part of the last input. If the input contains only a unary side length and a budget, the worst-distance problem belongs to Π₂ᴾ. NP-hardness under polynomial-time many-one reductions would imply P = NP. The paper leaves polynomial-time solvability of this size-only problem open.

### How the proof works

The construction assigns a cost to each satisfying assignment. A visible bit that disagrees with the printed board costs two additional slides. A designated bit can also incur a two-slide charge. For satisfiable formulas the minimum cost equals the exact puzzle distance. Under the same satisfiability assumption, the proof decodes any optimal solution. This controls both ends of improving walks even though the blank can move anywhere on the board.

The paper also studies replacing contiguous parts of a solution and minimizing distance over completions. The exponential query bound applies to the stated oracle model. It does not bound the time of algorithms that inspect the drawing directly.

### Verification

The module guide and commands below are shared by both languages. The Lean development checks the concrete formula-to-board constructions and the listed implications. Some complexity-class arguments, including general machine encodings, are given in the manuscript. The PDF checker tests rendering and metadata properties.

Run the first command block from the project root, one level above this directory. It uses Python 3.11 or later and Lean 4.8.0 with its bundled Init library. The final command rebuilds the selected dependency graph in a fresh temporary directory. If needed, append `--lean PATH` to specify the Lean executable.

For the second block, work in this directory. Use Tectonic 0.17.0 and follow [BUILD.md](BUILD.md) for the pinned official JMLR style if it is absent. The Chinese source uses SimSun, SimHei, KaiTi and FangSong. The two main TeX files work independently of the chapter drafts. Different font versions may change pagination or PDF hashes.

## 中文

### 输入和结论

本文研究边长可变的正方形数字华容道。网格中只有一个空格，每步将一个与空格上下左右相邻的数字块移入空格。目标局面中，数字块按行从小到大排列，空格位于右下角。给定解用逐步列出的移动序列表示。

| 输入与问题 | 结论 |
|---|---|
| 给定初始局面和步数上限，能否在规定步数内还原？ | NP 完全，已有经典结果 |
| 给定初始局面和一个合法解，该解是否最短？ | coNP 完全，即使每个连续真子段都是最短路，且更短的解只能比给定解少两步 |
| 给定初始局面和一个整数，最短解的长度是否恰好等于这个数？ | DP 完全 |
| 给定初始局面和指定首步，是否有最短解从这一步开始？ | Θ₂ᴾ 完全 |
| 给定两张标签表和步数上限，每个可达的补全局面能否分别在规定步数内还原？ | Π₂ᴾ 完全，即使所有补全局面都可解且最短解长度仅有两种可能值 |

补全时，每格从两张表的对应位置选取一个标签，所有标签各用一次。最后一问的输入包含两张表。若只给一元编码的边长和步数上限，问全体可达局面到目标局面的最大距离是否不超过该上限，则这一问题属于 Π₂ᴾ。若它在多项式时间多对一归约下为 NP 困难，就会推出 P = NP。仅给边长和步数上限时是否存在多项式时间算法，本文未解决。

### 证明思路

我们将布尔公式转化为数字华容道的初始局面。所有满足赋值共用同一个基准步数。可见变量的取值每与初始局面中的编码相差一位，代价就增加两步。还可以规定，指定变量取某一值时再增加两步。若公式可满足，最小代价恰好等于最短解的长度。在同一可满足性前提下，从任一最短解中都能恢复满足赋值。因此，即使网格内部没有障碍，仍可同时约束所有更短解的首步与末步。

本文还研究如何替换解中的连续子段，以及如何从所有补全局面中找出到目标局面距离最小者。指数查询下界只适用于文中规定的预言机模型，不能据此断言直接读取几何布局的算法也有指数时间下界。

### 复核方法

下方的模块索引和命令由中英文共用。Lean 验证了从布尔公式构造数字华容道实例的具体方法及所列推论。包括通用机器编码在内的部分复杂性理论论证见论文。PDF 检查程序用于检查排版和元数据。

第一组命令从项目根目录运行，即本目录的上一级。需要 Python 3.11 或更新版本，以及 Lean 4.8.0 和随附的 Init 库。最后一条命令在新建的临时目录中重建所选模块及其依赖。如有需要，可在命令末尾加 `--lean PATH` 指定 Lean 可执行文件。

第二组命令在本目录运行。使用 Tectonic 0.17.0。若缺官方 JMLR 样式，请按 [BUILD.md](BUILD.md) 获取指定版本。中文稿使用宋体、黑体、楷体和仿宋。两个 TeX 主文件均可脱离分章草稿独立编译。字体版本差异可能改变分页或 PDF 散列。

## Lean modules / Lean 模块索引

| Topic / 主题 | Source / 源文件 | Selected declarations / 代表性声明 |
|---|---|---|
| Formula and board / 从公式构造局面 | [GridRealization](../slider/GridRealization.lean) | `Grid.Realization.realization` |
| Cost and optimal directions / 步数与最优首步 | [GridRealOpt](../slider/GridRealOpt.lean) | `Grid.Realization.Ledger.unpack`, `via`, `must` |
| Reductions and counts / 归约与计数 | [GridTransfer](../reduction/GridTransfer.lean) | `Grid.compileDP`, `compileWorst`, `compileCount` |
| Three cells per bit / 每位三格 | [GridSharp](../slider/GridSharp.lean) | `Grid.Space.fixed_corner`, `sharp` |
| Alternating choices / 交替选择 | [GridRound](../slider/GridRound.lean) | `Grid.Round.winning`, `count` |
| Oracle queries / 预言机查询 | [GridSensor](../slider/GridSensor.lean) | `Grid.Dense.Blur.robust_sharp` |

### From the project root / 在项目根目录运行

```sh
python -B -X utf8 check/pair.py paper-grid
python -B -X utf8 check/lean_verify.py grid --list
python -B -X utf8 check/lean_verify.py grid
```

### From this directory / 在本目录运行

```sh
python -m pip install -r requirements.txt
python -B -X utf8 build.py paper.tex
python -B -X utf8 build.py paper-zh.tex
python -B -X utf8 check_pdf.py paper.pdf
python -B -X utf8 check_pdf.py paper-zh.pdf
```

## Licenses / 许可

Original manuscript text and this guide are licensed under CC BY 4.0. The Lean sources use MIT. The official JMLR style retains its upstream notices. See [STYLE-LICENSE](STYLE-LICENSE) for the helper scripts.

原创论文正文和本指南采用 CC BY 4.0 许可。Lean 源码采用 MIT 许可。官方 JMLR 样式保留上游声明。辅助脚本许可见 [STYLE-LICENSE](STYLE-LICENSE)。
