# Exponential Search with a Two-Move Manhattan Gap in the Sliding-Tile Puzzle

**Can an estimate miss two moves and still force a search through exponentially many boards?** Yes, for ordinary A\* and IDA\* with the unmodified Manhattan sum. On the same inputs, inspecting a four-cell obstruction and replaying a supplied solution certifies its optimality.

[English preprint](paper.pdf) · [中文论文](paper-zh.pdf) · [Proof index](../PROOFS.md)

For every side length n at least 512, put q = floor(n/256). A single solvable board with a row-major corner goal forces at least (q!)^q distinct expansions under every allowed tie order. This grows exponentially in the number of bits of a fixed-width board. The theorem is about these search rules. It makes no blanket claim about all solvers or the time needed on a typical instance. For every solvable board, Proposition 3 also characterizes each failed IDA* round using just the number of increases in Manhattan distance.

## Reproduce / 复核

Start in the directory containing `check` and `manuscript`. Use Python 3.11 or newer. No Python dependencies are needed for these four checks.

```sh
python -B -X utf8 check/pair.py
python -B -X utf8 check/slide24.py
python -B -X utf8 check/geodesics.py
python -B -X utf8 check/geodesics.py --kick
```

The first compares the two papers, including plotted data and the exact move word. The second reproduces Figure 3, independently checking the layer counts by a priority queue. The others replay all four choices at the smallest size of the general construction, without and with the six extra moves. Only the proof covers every side length.

## Lean proofs / 形式证明

Use Lean 4.8.0 with its bundled Init. The checker builds from sources in a temporary directory and uses no project package cache.

```sh
python -B -X utf8 check/lean_verify.py geodesic gap
python -B -X utf8 check/lean_verify.py geodesic gap fivecounts
```

The first command rebuilds the symbolic theorems and the short five-by-five optimality proof. The second includes the larger finite counting certificates. Pass `--lean PATH` to specify the Lean executable, `--jobs 1` for a sequential run, or `--report FILE.json` to save a report. The reference [report](../checks/unified1.json) lists each module, its source digest, its immediate imports and the declared axioms of the selected theorems.

For paper sources, see [BUILD.md](BUILD.md). The upstream JMLR style file is not redistributed. Use the exact, digest-pinned file indicated there. Run the same commands with `paper-zh.tex` and `paper-zh.pdf` for the Chinese edition, which uses Windows SimSun, SimHei and KaiTi. Both PDFs are independent preprints. Neither has a named author.

## Citation and licenses / 引用与许可

Suggested citation is *Exponential Search with a Two-Move Manhattan Gap in the Sliding-Tile Puzzle*, bilingual research preprint, 2026, version 1.0. Include the source location of the copy used.

* Original Lean and Python work is under the [MIT license](../LICENSE). The manuscript helpers retain the [template license](STYLE-LICENSE).
* The papers, original figures, LaTeX text, README and original explanations are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the title and version, cite the source, link the license and indicate changes.
* Referenced publications, the external style file, fonts, compiler and other external tools retain their own terms.
  
## 数字华容道中曼哈顿距离仅低估两步时的指数搜索下界

[中文预印本](paper-zh.pdf) · [英文预印本](paper.pdf) · [定理与复核入口](../PROOFS.md)

**估计值只比最短解的长度少两步，搜索还会有多难？** 在本文构造的数字华容道实例中，直接用所有数字块到目标位置的曼哈顿距离之和作为估计值，A\* 和 IDA\* 都要展开指数多个不同局面。对于同样的初始局面，按给出的移动序列走一遍，再检查四个格子，就能确认没有更短的解。

具体地，对每个边长 n ≥ 512，令 q 为 n/256 的整数部分。目标局面中的数字块从左到右逐行排列，空格在右下角。我们构造了一个可解的初始局面，使 A\* 至少要展开 (q!)^q 个不同局面。IDA\* 仅在最后一轮未找到解的搜索中就达到同一下界。即使评价值相同的结点可以任意选择，这个下界依然成立。若每个格子用相同的位数编码，下界随整个局面的编码长度呈指数增长。

这个结论针对论文规定的搜索规则和特定的初始局面。其他求解方法或随机实例的计算量需要另行分析。对于任意可解的初始局面，命题 3 还说明，只要统计路径上有多少步使曼哈顿距离之和增加，就能确定 IDA\* 在找到解之前各轮分别会展开哪些局面。

### 如何复核

请在同时包含 `check` 和 `manuscript` 的项目根目录运行上面的命令。第一组命令只使用 Python 3.11 或更新版本的标准库。

1. 第一条命令核对中英文论文中的公式、图表数据和移动序列。
2. 第二条命令复现图 3 的五阶数字华容道（24p）实例，并用优先队列独立核对各层的计数。
3. 后两条命令检查一般构造中边长最小的情形。每条命令都逐步执行四种置换选择对应的移动序列。第三条使用原序列，第四条在开头增加六步。对所有允许边长的结论由数学证明给出。

第二组命令使用 Lean 4.8.0 自带的 Init，在临时目录中从源码重新编译。第一条命令验证一般定理和五阶实例的最优性。第二条还验证该实例的两项有限计数，耗时较长。可以加 `--lean PATH` 指定 Lean 的路径，加 `--jobs 1` 改为串行运行，或加 `--report FILE.json` 保存核验记录。[参考记录](../checks/unified1.json) 列出了各模块的源码摘要、直接依赖及主要定理使用的公理。

重新编译论文的步骤见 [BUILD.md](BUILD.md)。请按说明取得指定版本的 JMLR 官方样式文件并核对校验值。中文版的源文件为 `paper-zh.tex`，编译生成 `paper-zh.pdf`，需要宋体、黑体和楷体。两版均为不署名预印本。

### 引用与许可

建议引用为《数字华容道中曼哈顿距离仅低估两步时的指数搜索下界》，中英文双语研究预印本，2026 年，第 1.0 版。请同时注明所用版本的来源。

* 原创 Lean 和 Python 代码采用 [MIT 许可](../LICENSE)。排版工具沿用[模板原有的许可](STYLE-LICENSE)。
* 论文、原创图表、LaTeX 正文、本说明及其他原创说明采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。使用时请注明篇名、版本和来源，附上许可链接，并说明所作改动。
* 外部文献、样式文件、字体、编译器及其他工具各自适用原有条款。
