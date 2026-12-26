# The Complexity of Shortest Torus Puzzle Solutions

[English preprint](paper.pdf) · [中文预印本](paper-zh.pdf) · [English source](paper.tex) · [中文源码](paper-zh.tex) · [Bibliography / 参考文献](references.bib)

## Scope and results

The input specifies a square Loopover board with distinct tiles. A move cyclically shifts one row or one column by **one** cell. The goal is fixed. Different action sequences count separately.

* Given a simple graph with $m$ vertices and maximum degree at most $\Delta\ge2$, the construction has side $n=3m\Delta+1$ and exact distance $(3\Delta-2)m+2p$, where $p$ is the minimum number of vertex-disjoint paths covering the graph. Singletons are allowed.
* Distance at most $k$ is NP-complete, distance exactly $k$ is DP-complete, and testing a supplied solution for optimality is coNP-complete. Optimality stays hard when every proper contiguous subword is shortest and the excess is either zero or two.
* Testing whether a fixed move can start some shortest solution is $\Theta_2^{\mathrm P}$-complete. The distance function is $\mathrm{FP}^{\mathrm{NP}[O(\log N)]}$-complete under polynomial-time metric reductions, with $N$ the input bit length. Estimating from above within any fixed factor $1+\epsilon$ with $0<\epsilon<1/2352$ is NP-hard.
* When $0\le k\le n$, counting words of length at most $k$ is #P-complete under metric reductions. Counting shortest words remains #P-hard given a known shortest word of length at most $n$.

The results require a specified input permutation. They do not settle a worst-case threshold given only side length and budget, arbitrary shifts charged as one move, or #P membership of unrestricted shortest-word counting.

## Reading and verification

Read Sections 2–3 for the model and the distance formula. Section 4 derives multiplicities. Sections 5–6 prove the decision lower bounds, and Sections 7–9 handle first moves and adaptive queries. Appendix A maps statements to Lean declarations.

Use the shared commands below in a working copy with sibling folders `paper-loop/` and [`loop/`](../loop/). Start in `paper-loop/`. Fetch the pinned `jmlr2e.sty` as described in [BUILD.md](BUILD.md) even for `--check-only`. The PDF checks need Python 3.11+ and [the pinned dependencies](requirements.txt). For a full rebuild install Tectonic 0.17.0 and the Chinese fonts SimSun, SimHei, KaiTi and FangSong. Omit `--cached` on first use to fetch TeX resources. `--check-only` checks existing files and refreshes the check logs. Rebuilding replaces the PDFs on success.

The proof check needs only Python's standard library and Lean 4.8.0 with `Init`. Put Lean on PATH or pass `--lean` with its absolute executable path. The reference run checked 101 modules and 276 axiom reports. The independent replay checks 64 distinct shortest words on the 13-by-13 example, 66 graph instances and 12 further words. Keep Python assertions enabled. The appendix identifies external hardness results, running-time arguments and general reachability proofs supplied in prose.

## 普通 Loopover 最短解问题的计算复杂度

普通 Loopover 的方块互不相同，排成一个方阵。每步可将任意一行向左或向右循环平移**一格**，也可将任意一列向上或向下循环平移**一格**。输入逐一给出所有方块的初始位置，目标局面固定。不同的移动序列分别计数。

* 给定一个有 $m$ 个顶点、最大度不超过 $\Delta$ 的简单图，取 $\Delta\ge2$。可以构造边长为 $n=3m\Delta+1$ 的局面，使最短距离恰为 $(3\Delta-2)m+2p$。其中 $p$ 是用顶点互不相交的路径覆盖全图所需的最少条数，允许单点路径。
* 判定能否在 $k$ 步内到达目标是 NP 完全问题，判定最短步数是否恰为 $k$ 是 DP 完全问题，判定给定解是否最短是 coNP 完全问题。即使给定解的每个真连续片段都已最短，且整个解只可能比最短解多零步或两步，最优性判定仍然困难。
* 固定一步移动后，判定是否存在以它为第一步的最短解是 $\Theta_2^{\mathrm P}$ 完全问题。记输入位长为 $N$，距离函数在多项式时间度量归约下为 $\mathrm{FP}^{\mathrm{NP}[O(\log N)]}$ 完全。对任意固定的 $0<\epsilon<1/2352$，求一个不低于最短距离且不超过其 $1+\epsilon$ 倍的估计值是 NP 困难的。
* 给定步数上限 $0\le k\le n$，求长度不超过 $k$ 的解的个数，在度量归约下是 #P 完全问题。即使已知一个长度不超过 $n$ 的最短解，求全部最短解的个数仍为 #P 困难。

上述归约需要明确给出初始局面。若只给边长和步数上限，判断所有可达局面能否在该上限内复原，还需要其他论证。本文也没有解决每步可平移任意格数的版本，或只给初始局面时求最短解总数是否属于 #P 的问题。

## 阅读与复核

第 2–3 节介绍模型并证明距离公式。第 4 节推导最短解的计数公式。第 5–6 节证明各项判定问题的下界。第 7–9 节说明如何用首步的可行性回答自适应查询。附录 A 列出主要定理对应的 Lean 声明。

复核时，请在工作副本中将 `paper-loop/` 与 [`loop/`](../loop/) 放在同一父目录下，从 `paper-loop/` 开始执行下方命令。即使用 `--check-only`，也请先按[构建说明](BUILD.md)取得指定版本的 `jmlr2e.sty`。检查 PDF 需要 Python 3.11 或更新版本以及[指定版本的依赖库](requirements.txt)。重新编译另需 Tectonic 0.17.0 以及宋体、黑体、楷体和仿宋。第一次编译时去掉 `--cached`，以便取得所需的 TeX 资源。`--check-only` 只核查现有文件并更新日志。重新编译成功后会替换原 PDF。

核查证明只需 Python 标准库和 Lean 4.8.0 自带的 `Init`。可将 Lean 加入 PATH，或用 `--lean` 指定可执行文件的绝对路径。原始记录包含 101 个模块和 276 份公理依赖报告。独立程序逐步核对 13 阶实例中的 64 个不同最短解，另检查 66 个图实例和 12 个解。运行时请保留 Python 断言。附录说明了哪些困难性结果来自文献，以及运行时间和一般可达性的论证范围。

## Commands / 复核命令

~~~sh
python -m pip install -r requirements.txt
python -B -X utf8 verify_pair.py --check-only
python -B -X utf8 verify_pair.py --cached
cd ../loop
python -B -X utf8 verify_paper.py
python -B -X utf8 check_lean.py --log lean-rerun.txt
~~~

## Maintenance / 长期维护

Keep both sources, labels and theorem names in sync. Retain the official preprint style and its notices as described in [BUILD.md](BUILD.md). Recheck both PDFs page by page after edits. Compare the proof sources with [the Lean record](../loop/lean-check.txt) in the standalone archive. Fonts and timestamps may change PDF hashes. Save new records separately when changing tool versions.

修改时请保持中英文源码、标签和定理名同步。按 [BUILD.md](BUILD.md) 保留官方预印本样式及其声明。修改后逐页检查两份 PDF，并在独立复核包中对照 [Lean 记录](../loop/lean-check.txt)核对证明源码的文件摘要。字体和时间戳可能影响 PDF 的文件摘要。更换工具版本后请另存复核记录。


