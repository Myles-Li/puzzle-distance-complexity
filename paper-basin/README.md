# Deep Local Minima of the Manhattan Heuristic in Sliding-Tile Puzzles

**数字华容道中曼哈顿距离和的局部极小值与线性势垒**

[English PDF](paper.pdf) · [中文 PDF](paper-zh.pdf) · [English](#english) · [中文](#chinese) · [Verification / 复核](#verify) · [Build / 排版](#build)

<a id="english"></a>
## English summary

How many moves must a solver spend making a puzzle look worse before it can improve? Even with just three misplaced tiles, the necessary rise in the Manhattan sum and the distance to the first improvement can both grow linearly with the side length. On a second family, one solvable board leads by strict descent to exponentially many distinct local minima.

The two PDFs present the same results and proofs. Each is self-contained. We use the ordinary $n\times n$ sliding-tile puzzle. A unit move exchanges the blank with one orthogonal neighbor. The goal $T$ lists the tiles in row-major order with the blank at bottom right. The score $M$ sums the Manhattan distances of the numbered tiles only.

### Start with three misplaced tiles

Section 10 changes the upper-left corner of $T$ from $(1,2)$ above $(n+1,n+2)$ to $(2,n+1)$ above $(1,n+2)$. The resulting board $Z$ has $M(Z)=4$. For every $n\ge3$ we get the following exact values.

| Quantity for $Z$ | Formula | $5\times5$ |
| --- | ---: | ---: |
| Least rise above 4 needed to reach a lower score | $2n-4$ | 6 |
| Fewest slides to any lower score | $4n-7$ | 13 |
| Fewest slides to the goal | $4n-4$ | 16 |
| Number of shortest solutions | $P=\binom{2n-4}{n-2}$ | 20 |
| Distinct boards on all shortest solutions, including both endpoints | $2\binom{2n-2}{n-1}-2+3P$ | 198 |

Appendix B explains how all the shortest solutions fit together. Each first brings the blank to $(2,2)$ using only up and left moves. The rest is forced. For $n\ge5$ there are exactly eight nearest improvements. On the displayed five-by-five instance these are eight of the 53,186 boards at distance 13. With exact remaining distance as its heuristic, A* can realize every expansion count from 16 to 197 under ordinary goal removal. Giving the goal priority among minimum-key ties changes the range to 16 through 196. These counts exclude the cost of computing the exact heuristic.

### What holds across board sizes?

- **Worst-case height and distance.** For $n\ge5$, Sections 7–9 and Appendix A give a solution with rise at most $2818n$ for every solvable non-goal board. A strict improvement is always within $67596n$ slides. These are separate bounds. The three-cycle gives matching linear lower bounds. Appendix A realizes the required exchanges by legal unit slides.
- **Many minima from one start.** For $n\ge512$, Sections 3–6 construct a common solvable start $S$. Every maximal strictly decreasing walk from $S$ stops short of the goal. With $q=\lfloor n/256\rfloor$, at least $(q!)^q=2^{\Theta(n^2\log n)}$ distinct strict minima are reachable in this way. Each marked minimum lies in its own connected region below a barrier of linear height.
- **Different costs on the same board.** From any marked minimum, greedy best-first graph search with a full frontier and duplicate elimination must expand a whole region of $2^{\Theta(n\log n)}$ boards before improving. Enforced hill-climbing, which starts a fresh unpruned breadth-first graph search for each improvement, solves that same board in $2^{\Theta(n)}$ expansions. Both claims allow arbitrary ties. For greedy search from the common start $S$, the result requires a suitable initial sequence of tie choices. These bounds concern the specified algorithms.
- **Prior work.** Finkelstein and Markovitch (1998) defined the radius to an improvement, studied breadth-first escape and observed growth with board size. Their example with score four uses two disjoint transpositions. Here we give a uniform linear upper bound for the ordinary Manhattan sum, matching growth and quantitative search comparisons. See the introduction and [bibliography](references.bib).

<a id="chinese"></a>
## 中文

在数字华容道中，即使只有三个数字块错位，想让曼哈顿距离和低于初值，也可能要让它先大幅增加。途中至少要增加多少？至少要走多少步才能首次低于初值？我们给出一族例子，这两个量都随边长线性增长。另一族例子表明，从同一个可解的初始局面出发，即便要求每步都使距离和减小，沿不同路径也能到达指数多个不同的局部极小点。

中英文两版都给出完整的结论和证明，可以独立阅读。本文研究标准 $n\times n$ 数字华容道。每步选一个与空格共边的数字块，将它移入空格。目标局面 $T$ 中，各数字块按行顺序排列，空格位于右下角。估计值 $M$ 是各数字块到目标位置的曼哈顿距离之和，不计空格。

### 只有三个数字块错位时

第 10 节从目标局面 $T$ 出发，只改动左上角的四格。把上排的 $(1,2)$ 和下排的 $(n+1,n+2)$ 分别改为 $(2,n+1)$ 和 $(1,n+2)$。所得局面 $Z$ 满足 $M(Z)=4$。下表列出对所有 $n\ge3$ 成立的精确公式，并给出五阶数字华容道（24p）的对应数值。

| 从 $Z$ 出发 | 公式 | $5\times5$ |
| --- | ---: | ---: |
| 估计值首次低于 4 之前，途中最高值与 4 之差的最小值 | $2n-4$ | 6 |
| 使估计值首次低于 4 的最少步数 | $4n-7$ | 13 |
| 最短解的步数 | $4n-4$ | 16 |
| 最短解条数 | $P=\binom{2n-4}{n-2}$ | 20 |
| 全部最短解经过的不同局面总数，含初始局面和目标局面 | $2\binom{2n-2}{n-1}-2+3P$ | 198 |

附录 B 给出全部最短解的共同结构。空格先只向上或向左移动，直至到达 $(2,2)$，此后每一步都唯一确定。对 $n\ge5$，在所有估计值更小的局面中，恰有八个离初始局面最近。五阶例子中，与初始局面相距 13 步的局面共有 53,186 个，只有这八个局面的估计值低于 4。如果 A* 采用到目标的精确距离作为估计值，在目标出队时停止，那么从 16 到 197 的每个整数都可能是展开次数。若在评价函数值最小的候选中优先选择目标，范围就变为 16 至 196。这些计数不含求出精确估计值的代价。

### 边长增大时，搜索代价如何变化？

- **最坏情况下的升幅和首次改进距离**　当 $n\ge5$ 时，对任一尚未复原的可解局面，都能找到一个解，使途中估计值相对初值的升幅不超过 $2818n$。此外，总能在 $67596n$ 步内让估计值低于初值。这两个上界分别成立，前面的三循环例子给出了同阶的线性下界。证明见第 7 至 9 节。附录 A 说明如何通过合法移动实现所需的换位。
- **从同一起点到达的局部极小点**　第 3 至 6 节对 $n\ge512$ 构造了一个可解的初始局面 $S$。从 $S$ 出发，只要每步都使估计值减小，无论如何选择，都会在到达目标前停下。令 $q=\lfloor n/256\rfloor$，至少有 $(q!)^q=2^{\Theta(n^2\log n)}$ 个不同的严格局部极小点可以这样到达。每个指定的极小点周围都有一道高度随边长线性增长的势垒。势垒下方的相应连通分量两两不交。
- **两种算法在同一初始局面下的展开次数**　从任一指定的极小点出发，贪心最佳优先图搜索若保留全部候选并去除重复局面，就必须在首次改进前展开整个连通分量，共 $2^{\Theta(n\log n)}$ 个局面。强制爬山法每轮重新进行不剪枝的广度优先图搜索，求得一个解共需 $2^{\Theta(n)}$ 次展开。两项结论都允许任意选择优先级相同的候选。若改从共同起点 $S$ 开始，贪心搜索的下界要求在开始阶段按适当次序选择同优先级的候选。这些界限只适用于文中规定的算法。
- **已有工作**　Finkelstein 与 Markovitch 在 1998 年把首次改进距离称为状态的半径，讨论了怎样用广度优先搜索走出局部极小点，并指出最大半径随规模增长。他们也给出一个估计值为 4 的例子，其中有两对互不相交的数字块对调了位置。本文针对曼哈顿距离和给出统一的线性上界与同阶下界，并定量比较了两种算法的搜索代价。详见引言和[参考文献](references.bib)。

<a id="verify"></a>
## Verification / 复核

From this directory, move to the sibling `landscape` directory. Use Python 3.11 or newer and Lean 4.8.0. The first command after `cd` assumes `lean` is on `PATH`. Otherwise replace the final `lean` with the path to the executable. The three simulations below need only the Python standard library.

请从本目录切换到同级目录 `landscape`，使用 Python 3.11 或更新版本及 Lean 4.8.0。执行 `cd` 后的第一条命令要求系统能直接找到 `lean`。若找不到，请将命令末尾的 `lean` 换成可执行文件的路径。其余三项模拟只需 Python 标准库。

~~~sh
cd ../landscape
python -B -X utf8 verify_search.py TinySolutions --lean lean
python -B -X utf8 check_tiny.py
python -B -X utf8 check_atlas.py
python -B -X utf8 check_geodesic.py
~~~

[verify_search.py](../landscape/verify_search.py) follows the imports of [TinySolutions](../landscape/TinySolutions.lean), which includes [TinyResult](../landscape/TinyResult.lean). It rebuilds from source in a fresh directory without using the project's cached `.olean` files. It prints SHA-256 hashes and checks the reported `#print axioms` lists against `propext`, `Classical.choice` and `Quot.sound`. Keep the repository's source tree intact. This proof target does not require another paper's TeX or PDF.

[verify_search.py](../landscape/verify_search.py) 从 [TinySolutions](../landscape/TinySolutions.lean) 出发，递归查找所有依赖，其中包括 [TinyResult](../landscape/TinyResult.lean)。脚本在新目录中从源码重新编译，不读取项目中已有的 `.olean` 文件。它列出各文件的 SHA-256 校验值，并确认 `#print axioms` 的输出中只出现 `propext`、`Classical.choice` 和 `Quot.sound`。复核时请保留仓库的源码目录结构。验证这些证明无需其他论文的 TeX 源码或 PDF。

All Lean declarations below are in `Geo.Basin`. The last three rows are independent simulations.  
下表中的 Lean 声明均位于 `Geo.Basin` 命名空间。最后三行列出独立模拟程序。

| Result | 复核内容 | Entry points / 入口 |
| --- | --- | --- |
| Height bounds and exact three-cycle costs | 势垒高度的界与三循环例子的精确代价 | [coincident](../landscape/BasinHeight.lean), [Tiny.extremes, Tiny.sharp](../landscape/TinyResult.lean) |
| Region sizes and forced greedy expansions | 连通分量的大小及贪心搜索必须展开的局面 | [districts](../landscape/BasinSearch.lean), [slice_bound](../landscape/BasinSlice.lean) |
| Improvement distance and enforced hill-climbing | 首次改进距离与强制爬山法的求解代价 | [Exit.all](../landscape/EscapeLength.lean), [Exit.solve_gap](../landscape/EscapeSolve.lean), [Tiny.both](../landscape/TinyResult.lean) |
| Eight nearest improvements and all shortest solutions | 八个最近的改进局面及全部最短解 | [Tiny.eight](../landscape/TinyEight.lean), [Tiny.exact_interval](../landscape/TinyAtlas.lean), [Tiny.exact_paths](../landscape/TinySolutions.lean) |
| Every attainable A* count under both tie conventions | 两种同优先级选择规则下 A* 所有可能的展开次数 | [Tiny.exact_spectrum, Tiny.guarded_spectrum](../landscape/TinyRange.lean), [Tiny.five](../landscape/TinySolutions.lean) |
| One five-by-five board, two greedy orders and two breadth-first tests | 五阶例子中的两种贪心搜索次序和两种广度优先搜索检验 | [check_tiny.py](../landscape/check_tiny.py) |
| Two radius-eight balls of 1,494 boards each at size five | 五阶例子中距起点、终点各不超过八步的局面分别有 1,494 个 | [check_atlas.py](../landscape/check_atlas.py) |
| Four marked minima from one start at size 512 | 512 阶例子中从同一初始局面到达的四个指定极小点 | [check_geodesic.py](../landscape/check_geodesic.py) |

<a id="build"></a>
## Build and page checks / 排版与版面复核

Run the following commands **in this directory**, with Tectonic 0.17.0 on `PATH`. On the first build Tectonic may download missing TeX components. With a populated cache, add `--cached` to each `build.py` command to work offline. The Chinese source uses SimSun, SimHei and KaiTi. For details of the official JMLR style and helper scripts see [BUILD.md](BUILD.md).

请在**本目录**运行下列命令，并确保系统能直接找到 Tectonic 0.17.0。首次编译时可能需要下载缺少的 TeX 组件。缓存完整后，可在每条 `build.py` 命令末尾加上 `--cached` 离线编译。中文排版使用宋体、黑体和楷体，对应 SimSun、SimHei 和 KaiTi。有关 JMLR 官方样式及辅助脚本的说明见 [BUILD.md](BUILD.md)。

~~~sh
python -m pip install -r requirements.txt
python -B build.py paper.tex
python -B check_pdf.py paper.pdf
python -B build.py paper-zh.tex
python -B check_pdf.py paper-zh.pdf
~~~

| Source | 源码 | English | 中文 |
| --- | --- | --- | --- |
| Main file | 主文件 | [paper.tex](paper.tex) | [paper-zh.tex](paper-zh.tex) |
| Sections 8–9 | 第 8 至 9 节 | [exit-en.tex](exit-en.tex) | [exit-zh.tex](exit-zh.tex) |
| Section 10 | 第 10 节 | [corner-en.tex](corner-en.tex) | [corner-zh.tex](corner-zh.tex) |
| Appendix B | 附录 B | [atlas-en.tex](atlas-en.tex) | [atlas-zh.tex](atlas-zh.tex) |

Both sources share `schedule.tex`, `sequence.tex`, `stamp.tex`, `rail.tex`, `atlas-bars.tex` and `references.bib`. Both use the official `jmlr2e.sty` with its `preprint` option and omit author details from the page and PDF metadata. This is an independent research manuscript. The style implies no submission or endorsement.

中英文两版共用 `schedule.tex`、`sequence.tex`、`stamp.tex`、`rail.tex`、`atlas-bars.tex` 和 `references.bib`。两份主文件都采用官方 `jmlr2e.sty` 的 `preprint` 选项，正文与 PDF 元数据均不列作者。本文是独立研究稿，采用该样式不代表已向 JMLR 投稿或已获认可。

On 26 December 2026 each version was rebuilt twice offline, with identical hashes across the two builds of that version. Every page was rendered and inspected, including Figures 1–4, Table 1, both appendices and the references. TeX reported underfull spacing and no overfull boxes. The PDF checks raised no flags. Hashes below identify the supplied files. A different font or toolchain can change the output.

2026 年 12 月 26 日，中英文两版各离线编译两次，每一版两次输出的校验值均一致。所有页面均已渲染并逐页检查，范围包括图 1 至图 4、表 1、两份附录和参考文献。TeX 提示部分行或页面留白较多，未报告内容溢出。两份 PDF 均通过自动检查。下表的校验值用于识别随附文件。更换字体或编译环境可能改变输出。

| File / 文件 | Pages / 页数 | Flags / 标记 | SHA-256 |
| --- | ---: | ---: | --- |
| [paper.pdf](paper.pdf) | 20 | 0 | `15c6052a63ba845e592c042457960759d9cd7cec2fdf23513c4bf78caae695a6` |
| [paper-zh.pdf](paper-zh.pdf) | 19 | 0 | `7ca858982e5f18f6667260ba1675bbe007d3ad669e11e3487bb10e9f4dc667e5` |
| [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) | — | — | `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3` |
