# Attaining the Manhattan Bound in Sliding Puzzles · 数字华容道的最少步数能否达到曼哈顿下界

[English](#english) · [中文](#中文)

| Edition / 版本 | Preprint / 论文 | Source / 源码 |
|---|---|---|
| English | [30 pages](paper.pdf) | [paper.tex](paper.tex) |
| 中文 | [27 页](paper-zh.pdf) | [paper-zh.tex](paper-zh.tex) |

## English

**Given a solution just two moves above the Manhattan bound, can we save those two moves?** Deciding this is NP-complete. Deciding whether the supplied solution is optimal is coNP-complete.

The input includes the entire square board. Each move slides one numbered tile into a neighboring blank. The goal has tiles in row order and the blank in the lower-right corner. Write $M$ for the sum of Manhattan distances of the numbered tiles and $d$ for the minimum number of slides to the goal. A *strict solution* has length $M$. Every slide changes the sum by exactly one, so any solution of length $M+2$ can be shortened only to length $M$.

### Results and scope

| Where | What the paper proves |
|---|---|
| Theorem 1 | A satisfiable formula gives $d=M$, an unsatisfiable one gives $d=M+2$. The construction supplies an $M+2$ solution in both cases. The blank starts at home, and every numbered tile starts within two steps of its goal. |
| Theorems 16, 17 and 19 | Fix a positive rational $\rho$ and put $v=M+\lfloor\rho M\rfloor$. Testing $d\le v$ is NP-complete. Testing $d=v$ is DP-complete, even with a solution of length $v+2$ supplied. This last length is measured from the comparison value. |
| Theorems 22 and 23 | Satisfying assignments correspond bijectively to strict solutions. Given a strict solution, deciding whether another shortest solution exists is NP-complete, and deciding uniqueness is coNP-complete. Counting the other shortest solutions is #P-complete under parsimonious reductions. |

Section 1.1 compares earlier results. Section 10 gives a separate counting reduction via independent sets that extracts a block of bits from a single answer. Section 12 explains the formal checks and examples. The first compiler has minimum side 1755. The compiler in Section 11 gives side 259 for the empty conjunction with no variables. These values describe the respective constructions. Neither bounds all possible reductions from below.

### Reproduce

From the repository root, use Python 3.11 or later. The first command lists the proof dependencies. The second rebuilds them in a clean temporary directory with Lean 4.8.0 and its bundled Init library. If Lean is outside your search path, add `--lean PATH` with the path to its executable.

~~~sh
python -B -X utf8 check/lean_verify.py excess --list
python -B -X utf8 check/lean_verify.py excess --jobs 4 --report excess.json
~~~

The [proof entry point](../models/ExcessChecks.lean) imports the construction and checks 53 declarations across a dependency graph of 422 modules. The [target list](../check/targets.json) names the declarations. The verifier checks their axiom dependencies against propositional extensionality, classical choice and quotient soundness. [The board statements](../loop/MDFNamedPhysical.lean) start from the actual array produced from a formula with integer variable names. [The encoding proofs](../loop/MDFShortRestore.lean) cover writing and reading witnesses and count record operations. The paper supplies the complexity-class arguments, interpretation of the machine model and use of sparsification.

The independent replay checks covered five examples of the first compiler, six examples with the extra ordering constraints, and two examples with a supplied shortest solution. In the last pair the empty conjunction had zero or one declared variable. There were respectively one and two other shortest solutions. These finite tests check implementations. The general count follows from the bijection.

For typesetting, use the [build instructions](BUILD.md) to obtain the pinned JMLR style and [Python dependencies](requirements.txt). Each main TeX file is self-contained apart from the style, packages and [shared bibliography](references.bib). The Chinese build uses SimSun, SimHei and KaiTi. Both editions have 45 labels, 82 cross-references and seven cited works. Two local builds agreed byte for byte for each language. Both PDFs passed the layout checker and page-by-page inspection. Font versions and source timestamps may change PDF hashes.

## 中文

**已知一条只比曼哈顿下界多两步的解，能省去这两步吗？** 判定能否省去这两步是 NP 完全的，判定给定的解是否最优是 coNP 完全的。

数字华容道的初始局面在正方形网格上逐格给出。每步可以把空格上、下、左、右相邻的一个数字块移入空格。目标局面中，数字从左到右、从上到下依次递增，右下角为空格。记各数字块到目标位置的曼哈顿距离之和为 $M$，最少步数为 $d$。恰好用 $M$ 步复原的解称为*严格解*。每步都使距离和增加一或减少一，因此一条 $M+2$ 步解只要还能缩短，就一定能缩短到 $M$ 步。

### 主要结论及适用范围

| 位置 | 结论 |
|---|---|
| 定理 1 | 原公式可满足时 $d=M$，不可满足时 $d=M+2$。两种情形都能直接给出一条 $M+2$ 步解。空格一开始就在目标位置，每个数字块离目标位置至多两格。 |
| 定理 16、17、19 | 固定正有理数 $\rho$，令 $v=M+\lfloor\rho M\rfloor$。判定 $d\le v$ 是 NP 完全的，判定 $d=v$ 是 DP 完全的。即使已知一条长度为 $v+2$ 的解，精确判定的结论仍成立。这里多出的两步是相对于指定值而言。 |
| 定理 22、23 | 满足赋值与严格解一一对应。给定一条严格解时，判定是否还有另一条最短解是 NP 完全的，判定最短解是否唯一是 coNP 完全的。计算其余最短解的条数在保数归约下是 #P 完全的。 |

第 1.1 节比较了已有结果。第 10 节给出一种经由独立集的计数归约，只需从一次查询的答案中取出连续若干个二进制位。第 12 节说明形式化验证的范围并给出算例。第一种构造的最小网格边长为 1755。对不含变量的空合取式，第 11 节的构造给出的网格边长为 259。这两个数分别取决于各自的构造方法，均不能作为所有归约都必须达到的边长下界。

### 复核方法

在仓库根目录下运行以下命令，需要 Python 3.11 或更新版本。第一条命令列出证明依赖，第二条命令在空的临时目录中，使用 Lean 4.8.0 及其自带的 Init 库从源码重新编译。若系统找不到 Lean，可追加 `--lean PATH`，将 PATH 替换为可执行文件的路径。

~~~sh
python -B -X utf8 check/lean_verify.py excess --list
python -B -X utf8 check/lean_verify.py excess --jobs 4 --report excess.json
~~~

[证明入口](../models/ExcessChecks.lean) 的依赖关系涉及 422 个模块，直接核查[清单](../check/targets.json)中的 53 项声明。复核程序检查这些声明依赖的公理是否仅限于命题外延性、经典选择和商类型健全性。[初始局面的构造定理](../loop/MDFNamedPhysical.lean) 直接针对由公式生成的局面数组，公式中的变量名用整数表示。[编码与解码证明](../loop/MDFShortRestore.lean) 涵盖见证的写入和读回，并给出记录操作次数的上界。复杂度类的论证、机器模型的解释以及稀疏化的应用见论文。

我们还独立地逐步执行并核对了三组算例中的移动序列，包括第一种构造的五例、增加次序约束后的六例，以及附有一条最短解的两例。最后两例都是空合取式，分别声明零个和一个变量。除已知的解以外，分别还有一条和两条最短解。这些算例用来检查程序实现，一般情形下的计数结论由双射证明保证。

重新排版时，可依照[构建说明](BUILD.md) 取得指定版本的 JMLR 样式并安装 [Python 依赖](requirements.txt)。两份 TeX 主文件各自包含完整正文，另需样式、宏包和[共用文献表](references.bib)。中文使用 SimSun、SimHei 和 KaiTi。两版各有 45 个标签、82 处交叉引用和 7 条参考文献。每版在同一环境下独立编译两次，两次生成的 PDF 逐字节相同。两份 PDF 均通过版式检查和逐页目检。字体版本与源文件时间戳可能影响 PDF 的哈希值。
