# Manhattan distance and shared lines in the sliding-tile puzzle · 数字华容道中的曼哈顿距离与共享线路

[English manuscript](paper.pdf) · [中文论文](paper-zh.pdf) · [English](#english) · [中文说明](#chinese)

<a id="english"></a>
## English

### Results and model

One move exchanges the blank with a single orthogonally adjacent tile. The target of the $n\times n$ board has the numbered tiles in row-major order and the blank in the bottom right corner. Let $M$ be the sum of the numbered tiles' Manhattan distances to their homes, $\mathrm{OPT}$ the shortest solution length and $L$ the length returned by the algorithm. The probability distribution is uniform on solvable boards. The algorithms are deterministic.

| Result | Bound | Where to read |
| --- | --- | --- |
| Every solvable input | $M\le\mathrm{OPT}\le L\le M+O(n^{5/2})$ | Theorem 1, Sections 2–5 |
| First moving-line construction | $\mathbb E[L-M]=O(n^{42/17}\log^2 n)$ | Theorem 1, Sections 6–10 |
| Two orders of travel | $\mathbb E[L-M]=O(n^{12/5}\log^5 n)$ | Theorem 11, Section 11 |
| Variance of each of $\mathrm{OPT},M,\mathrm{OPT}-M$ | $O(n^4)$ | Theorem 13, Appendix A.2 |
| Deterministic conditional counting | $\Pr\{L-M>C n^{12/5}\log^5 n\}\le \exp(-\Omega(n^{4/5}\log^{10}n))$ for some $C$ | Theorem 14, Appendix A.3 |

The mean of $M$ is exactly $2(n^3-n)/3-(n-1)$. The same excess bounds apply to the optimum. The test in Section 11 fails with probability at most $\exp(-\Omega(n^{1/10}))$. The stronger tail for the optimum follows from its mean and concentration. For the solver, the proof uses conditional counts to construct a nearby solvable board that passes all rectangle tests. It bounds the number of changed Fisher–Yates choices and charges the legal slides needed to reach the new board. The finer bounds apply to typical inputs. They do not establish an exact optimum or a hardness result.

### Reading the sources

Start with [paper.tex](paper.tex) or [paper-zh.tex](paper-zh.tex). Both include the diagrams [line.tex](line.tex) and [plan.tex](plan.tex) and use [references.bib](references.bib). Section 11 is in [fold.tex](fold.tex) and [fold-zh.tex](fold-zh.tex). Appendix A is in [spread.tex](spread.tex) and [spread-zh.tex](spread-zh.tex). The [review record](复核记录.md) includes source comparisons, build details and hashes. This is an independent preprint with no submission or endorsement implied.

### What is verified

The Lean 4.8 proofs use the core library. [SlideCore.Run](../SlideCore.lean) counts actual adjacent swaps with the blank and permits unused budget. The formal bounds hold for $n\ge5$. Smaller boards can be handled by finite search. Explicit thresholds in the formal constructions are large, so they give no small-board performance prediction.

| Statement | Entry point |
| --- | --- |
| Local moves and all-input bound | [SlideCore.local_transport](../formal/LocalTransport.lean), [Freight.square_bound](../models/FreightFinal.lean) |
| First test for $n\ge 2^{374}$ and all-size mean bound | [Ticket.Scale.complete](../sparse/MeanComplete.lean), [Ticket.Scale.main](../sparse/MeanMain.lean) |
| Folded test for $n\ge 2^{440}$ and all-size mean bound | [Ticket.Fold.Unit.complete](../sparse/CrossComplete.lean), [Ticket.Fold.Unit.main](../sparse/CrossMain.lean) |
| Two-sided tails, variance and sharper upper tail for $\mathrm{OPT}-M$ | [BoardSpread.statistics](../audit/AvgStats.lean), [BoardSpread.explicit_tail](../audit/AvgLimit.lean) |
| Change count and joint slide budget | [BoardSpread.Steer.moment](../formal/SteerMass.lean), [BoardSpread.Steer.every_size](../formal/SteerResult.lean) |
| Exact conditional score and permutation output | [BoardSpread.Steer.score_fast](../formal/SteerCount.lean), [BoardSpread.Steer.execute_eq](../formal/SteerExec.lean) |

Lean verifies the finite counts and slide budgets. In Theorem 14, for any given test list and input, the table-based computation gives the same change count and final board as exhaustive conditional summation. The proofs of polynomial time for constructing the test list, evaluating the counts in bit operations and generating individual slides are in Section 12 and Appendix A.3. They do not certify the running time of an extracted implementation. Related work on multiplicative conditional choices includes [Etesami, Mahloujifar and Mahmoody, SODA 2020](https://doi.org/10.1137/1.9781611975994.21).

### Reproduction

Keep the neighboring source directories in their relative positions. With Python 3.11 or newer and Lean 4.8 on the path, start in this directory. The [checker](../sparse/verify_delivery.py) builds imports in a fresh directory and checks reported axioms against the three standard ones. Use the first command after changing directory for the folded theorem, or the second for both mean results, concentration, conditional counting and the final slide guarantee.

~~~sh
cd ../sparse
python -B -X utf8 verify_delivery.py lean sparse.CrossMain
python -B -X utf8 verify_delivery.py lean sparse.CrossMain sparse.MeanMain AvgStats AvgLimit AvgFortyTwo SteerExec
~~~

From this directory, verify that both editions have the same labels, cross-references and citations with the following command.

~~~sh
python -B -X utf8 ../check/editions.py paper-transport
~~~

To rebuild both PDFs, return to this directory. Use Tectonic 0.17 and the dependencies in [requirements.txt](requirements.txt). The Chinese edition uses SimSun, SimHei and KaiTi. Add the option --cached to each build when the TeX cache is complete. If the style is absent, obtain the pinned JMLR file from [BUILD.md](BUILD.md). The reference PDFs use `SOURCE_DATE_EPOCH=1798281601`. A rebuild after unpacking may otherwise embed a different timestamp. The PDF checks supplement visual inspection.

~~~sh
python -B -X utf8 build.py paper.tex
python -B -X utf8 check_pdf.py paper.pdf
python -B -X utf8 build.py paper-zh.tex
python -B -X utf8 check_pdf.py paper-zh.pdf
~~~

<a id="chinese"></a>
## 中文

### 结论与模型

数字华容道中，每步将与空格水平或竖直相邻的一个数字块移入空格。在 $n\times n$ 方格阵的目标局面中，数字块按编号从左至右、从上至下排列，右下角为空格。记各数字块到目标位置的曼哈顿距离之和为 $M$，最短解的步数为 $\mathrm{OPT}$，算法输出的移动序列长度为 $L$。算法是确定性的。下文的概率和期望均以初始局面在所有可解局面中均匀选取为前提。

| 结论 | 上界 | 论文位置 |
| --- | --- | --- |
| 任意可解局面 | $M\le\mathrm{OPT}\le L\le M+O(n^{5/2})$ | 定理 1，第 2 至 5 节 |
| 分阶段调整线路位置 | $\mathbb E[L-M]=O(n^{42/17}\log^2 n)$ | 定理 1，第 6 至 10 节 |
| 两种移动次序与跨阶段调度 | $\mathbb E[L-M]=O(n^{12/5}\log^5 n)$ | 定理 11，第 11 节 |
| $\mathrm{OPT},M,\mathrm{OPT}-M$ 三者各自的方差 | $O(n^4)$ | 定理 13，附录 A.2 |
| 确定性条件计数 | 对某个常数 $C$ 有 $\Pr\{L-M>C n^{12/5}\log^5 n\}\le \exp(-\Omega(n^{4/5}\log^{10}n))$ | 定理 14，附录 A.3 |

$M$ 的均值恰为 $2(n^3-n)/3-(n-1)$。上述额外步数的估计也适用于最短解。第 11 节的检验失败概率至多为 $\exp(-\Omega(n^{1/10}))$。对最短解，由均值和集中性可以推出更强的上尾估计。对算法实际生成的移动序列，证明则利用条件计数构造一个与初始局面相近且通过全部矩形检验的可解局面，估计 Fisher–Yates 编码中改选的次数，并计入两个局面间的全部合法移动。较强的步数上界适用于典型局面。本文没有给出精确求最短解的算法或计算困难性下界。

### 论文源文件

主文件为 [paper.tex](paper.tex) 和 [paper-zh.tex](paper-zh.tex)。两版共用两张图的源文件 [line.tex](line.tex)、[plan.tex](plan.tex) 和文献表 [references.bib](references.bib)。第 11 节见 [fold.tex](fold.tex) 和 [fold-zh.tex](fold-zh.tex)，附录 A 见 [spread.tex](spread.tex) 和 [spread-zh.tex](spread-zh.tex)。[复核记录](复核记录.md) 列出原始文献、编译信息和文件哈希值。本文为独立预印本，采用期刊样式不表示已经投稿或得到期刊认可。

### 验证范围

形式化证明使用 Lean 4.8 核心库。[SlideCore.Run](../SlideCore.lean) 把空格与相邻数字块的一次交换计为一步，允许在达到步数上限之前结束。已验证的上界适用于 $n\ge5$，更小的实例可以通过有限搜索求解。两种精细构造的显式启用阈值很高，不能据此预测小规模实例的实际表现。

| 证明内容 | 对应定理 |
| --- | --- |
| 局部移动与任意可解局面的步数上界 | [SlideCore.local_transport](../formal/LocalTransport.lean)、[Freight.square_bound](../models/FreightFinal.lean) |
| 适用于 $n\ge 2^{374}$ 的第一种检验及各规模的均值上界 | [Ticket.Scale.complete](../sparse/MeanComplete.lean)、[Ticket.Scale.main](../sparse/MeanMain.lean) |
| 适用于 $n\ge 2^{440}$ 的折叠布局检验及各规模的均值上界 | [Ticket.Fold.Unit.complete](../sparse/CrossComplete.lean)、[Ticket.Fold.Unit.main](../sparse/CrossMain.lean) |
| 双侧尾界、方差及 $\mathrm{OPT}-M$ 的更强上尾估计 | [BoardSpread.statistics](../audit/AvgStats.lean)、[BoardSpread.explicit_tail](../audit/AvgLimit.lean) |
| 改选次数与同时满足两种估计的步数上限 | [BoardSpread.Steer.moment](../formal/SteerMass.lean)、[BoardSpread.Steer.every_size](../formal/SteerResult.lean) |
| 条件计数的精确得分及构造新局面的程序 | [BoardSpread.Steer.score_fast](../formal/SteerCount.lean)、[BoardSpread.Steer.execute_eq](../formal/SteerExec.lean) |

Lean 验证了有限计数和步数上界。对于定理 14 中任意给定的检验清单和初始局面，查表计算得到的改选次数和新局面与遍历所有填法求和的结果完全一致。第 12 节及附录 A.3 证明构造检验清单、按位计算得分和逐步生成移动序列均只需多项式时间。由证明提取的程序的运行时间未经形式化验证。按比例比较条件期望的相关方法见 [Etesami、Mahloujifar 和 Mahmoody，SODA 2020](https://doi.org/10.1137/1.9781611975994.21)。

### 复核

请保留相邻源码目录的相对位置，并将 Python 3.11 或更新版本和 Lean 4.8 加入系统路径。从本目录切换到下文指定的目录后，任选一条 Python 命令即可。第一条复核折叠布局的均值定理，第二条复核两项均值上界、集中性、条件计数及最终的步数保证。[复核程序](../sparse/verify_delivery.py) 在空目录中构建依赖，并检查证明所用的公理是否限于三项标准公理。

~~~sh
cd ../sparse
python -B -X utf8 verify_delivery.py lean sparse.CrossMain
python -B -X utf8 verify_delivery.py lean sparse.CrossMain sparse.MeanMain AvgStats AvgLimit AvgFortyTwo SteerExec
~~~

从本目录执行以下命令，可核对两版的标签、交叉引用和引文是否一致。

~~~sh
python -B -X utf8 ../check/editions.py paper-transport
~~~

要重建两份 PDF，回到本目录，使用 Tectonic 0.17 和 [requirements.txt](requirements.txt) 所列依赖。中文稿使用宋体、黑体和楷体。TeX 缓存齐全时可给两条编译命令分别加上 --cached。若缺少样式文件，按 [BUILD.md](BUILD.md) 获取指定版本的 JMLR 官方文件。随附 PDF 使用 `SOURCE_DATE_EPOCH=1798281601`，解包后重建时若未设置该变量，嵌入的时间戳可能不同。PDF 检查程序用于辅助逐页目视检查。

~~~sh
python -B -X utf8 build.py paper.tex
python -B -X utf8 check_pdf.py paper.pdf
python -B -X utf8 build.py paper-zh.tex
python -B -X utf8 check_pdf.py paper-zh.pdf
~~~
