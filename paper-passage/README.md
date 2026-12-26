# Do most shortest sliding puzzle solutions cross a fixed edge?

[English](#english) · [中文](#中文) · [English PDF](paper.pdf) · [中文 PDF](paper-zh.pdf)

## English

**The decision is PP-complete.** The input explicitly lists a square board. Moves swap the blank with a horizontal or vertical neighbor. The target is row order with the blank at the lower right. Distinct words of blank directions count as distinct solutions.

Number rows and columns from one. The undirected horizontal edge is fixed by the side length alone.

$$
H_n=\{(n-9,n-409),(n-9,n-408)\}.
$$

Does the blank traverse this edge in **strictly more than half** of all shortest solutions? Either direction counts. A solution that visits it repeatedly counts once. Ties, unsolvable boards, malformed inputs and boards with no such edge are rejected.

### Results and limits

| Input or restriction | Result |
| --- | --- |
| Board alone | PP-complete, with no supplied length |
| A verified solution of length $M$, the sum of the numbered tiles’ Manhattan distances | PP-complete, even with the blank at its goal and every tile at most two steps from home |
| Two verified length-$M$ solutions, one crossing and one avoiding the edge | PP-complete. Hardness persists when the crossing fraction is between $1/4$ and $3/4$ |
| A claimed optimum length or optimal word, with false claims rejected | PP-complete |
| Count length-$M$ solutions crossing the edge, or count crossing shortest solutions with a supplied length-$M$ solution | #P-complete under parsimonious reductions |
| Count crossing shortest solutions on an arbitrary board | #P-hard. The article does not establish membership in #P |

A supplied word still counts in the denominator. A promised correct optimum length also gives a #P counting procedure on that promise. A length-$M$ solution certifies its own optimality because every move changes the sum by one.

The construction uses Theorem 22 of the [companion preprint](../paper-excess/paper.pdf). For an ordered NAND circuit with $v$ listed inputs, $q$ gates and $N$ accepting inputs, it gives a board of side $136(16v+37q+31)+123$. There are exactly $2^v$ shortest words, one per input, and exactly $N$ cross the horizontal edge. A single NAND gives four words. Inputs 00, 01 and 10 give horizontal crossings, and 11 gives a vertical crossing. The two-certificate version adds two input bits and four gates, producing $2^v+2N$ crossings among $4\cdot2^v$ words.

The upper bound uses [Parberry’s cubic length bound](https://ianparberry.com/pubs/saml.pdf) for solvable boards. Two integers encode counts at every length. The first nonempty length determines their comparison, including a rejection bias for ties. The extra selector needs $4(L+1)^2$ bits for length bound $L$. See [the article](paper.pdf), [source](paper.tex) and [bibliography](references.bib) for the proofs and sources.

### What Lean checks

The main root is [MDBUnrestricted](../reduction/MDBUnrestricted.lean). The separate circuit root is [MDTwinMargin](../reduction/MDTwinMargin.lean).

| Claim | Module and declaration |
| --- | --- |
| Local steps and the undirected edge | [MDBCorner](../reduction/MDBCorner.lean) · `MDCalls.RouteBook.raw_corner`, [MDBPassage](../reduction/MDBPassage.lean) · `MDBudget.Passage.read_mode` |
| Input–word bijection and crossing bit | [MDBPoll](../reduction/MDBPoll.lean) · `MDBudget.Ballot.correspondence`, `complete`, `truth` |
| Majority and explicit row array with a supplied solution | [MDBVoters](../reduction/MDBVoters.lean) · `MDBudget.Ballot.majority`, [MDBPassageResult](../reduction/MDBPassageResult.lean) · `MDBudget.Ballot.delivered` |
| Digit comparison, field size and padding | [MDDigits](../reduction/MDDigits.lean) · `MDBudget.Digits.bounded`, [MDWeight](../reduction/MDWeight.lean) · `MDBudget.Weighted.capacity`, [MDWeightedWords](../reduction/MDWeightedWords.lean) · `MDBudget.Weighted.votes_ok` |
| Actual legal words from any initial blank, with and without a length claim | [MDBAnyBoard](../reduction/MDBAnyBoard.lean) · `MDBudget.AnyBoard.genuine`, [MDBUnrestricted](../reduction/MDBUnrestricted.lean) · `MDBudget.AnyBoard.verify_length`, `unrestricted` |
| Both known input values, exact count and fraction | [MDTwinCircuit](../reduction/MDTwinCircuit.lean) · `MDFlow.Boolean.Twin.both`, [MDTwinMargin](../reduction/MDTwinMargin.lean) · `MDFlow.Boolean.Twin.tally`, `margin` |

The general-board theorem takes a legal board representation and a bound $L$ on the length needed when solvable. It uses the actual initial blank and allows any chosen endpoints. The Lean proofs check the combinatorial constructions, row counts, branch arithmetic and stated operation tallies. The cubic bound, simulation on the standard machine model and complexity-class conclusions are arguments in the paper. In particular, the tallies do not measure Lean execution time.

### Reproduce

Run these commands inside this directory. The first two use the Python 3.11+ standard library. Both check the pinned `jmlr2e.sty` file, so obtain it first as described in [BUILD.md](BUILD.md).

~~~sh
python -B -X utf8 verify.py --demo
python -B -X utf8 verify.py
~~~

The demo enumerates the six successful local visit orders, checks the NAND example without allocating the large board, and makes 34,425 small comparisons of lengths and weights plus 1,033 checks of the two-certificate formula. The default command also compares every recorded SHA-256 digest and import order against the sources and checks the named declarations. It does not recompile Lean.

For a clean proof replay use Lean 4.8.0. Put its executable on PATH or pass `--lean PATH` with the full path to the executable.

~~~sh
python -B -X utf8 verify.py --replay
~~~

[The replay script](../reduction/check_hamming.py) builds each root from source inside a fresh temporary directory. Its import path excludes old project caches. See the JSON records for the [general-board proof](../reduction/一般局面多数复核.json), [circuit extension](../reduction/两类已知解复核.json), [explicit reduction](../reduction/最短解通过边复核.json) and [weight calculation](../reduction/加权多数复核.json). They list import dependencies and, for the audited declarations, the result of `#print axioms`. The allowed list is `propext`, `Quot.sound` and `Classical.choice`. The two intermediate records overlap the main proof.

The complete run has 334 modules in the main root and 41 in the circuit root, with 336 distinct source modules in their union. The first records 1,120 audited declarations including 647 theorems. The second records 29 including 15 theorems. For a small independent replay of the weighted comparison, run `python -B -X utf8 ../reduction/check_hamming.py --weights` (four modules).

For a portable copy, run `python -B -X utf8 verify.py --files` from this directory after unpacking the complete archive. Copy the printed paths, relative to the parent of this directory, preserving bytes and folder structure. Some Lean files use mixed line endings. Keep Git from normalizing these files, for example with a root `*.lean -text` attribute before adding the files. The check runs without a prebuilt Lean cache. In a copy containing only this article, use `--demo`.

### Typesetting

[Build instructions](BUILD.md) and [requirements](requirements.txt) cover the official JMLR preprint style, Tectonic and PDF checker. With the TeX cache populated and SimSun, SimHei and KaiTi installed, run

~~~sh
python -B -X utf8 verify.py --demo --build --pdf
~~~

The [first](recompile.log) and [second](recompile-2.log) offline builds used Tectonic 0.17.0, Python 3.12.14, pypdf 6.21.4 and pdfplumber 0.11.9. Each PDF matched its own hash across builds. The six English and five Chinese pages passed the layout checks and were inspected individually. Chinese typesetting depends on local Windows fonts. The unmodified style and helper notices are retained. No journal affiliation is implied.

## 中文

**数字华容道中，经过指定边的最短解是否过半？** 我们证明，这个判定问题是 **PP 完全的**。输入按行给出正方形网格中每个格子的内容。每步将一个与空格上下或左右相邻的数字块移入空格。在目标局面中，数字块按行递增排列，空格位于右下角。空格的移动序列不同，就视为不同的解。

行和列均从 1 开始编号。只要知道网格边长，就能确定下面这条无向横边。

$$
H_n=\{(n-9,n-409),(n-9,n-408)\}.
$$

当空格从这条边的一个端点移到另一个端点时，就算经过了这条边。两个方向都算。同一个解即使多次经过这条边，也只计一次。只有这样的解占全部最短解的比例**严格超过一半**，答案才是肯定的。两类解数相等、局面无解、输入格式有误或指定边不存在时，一律拒绝。

### 结论及适用范围

| 问题与输入条件 | 复杂性结论 |
| --- | --- |
| 只给出初始局面，判定经过指定边的最短解是否过半 | PP 完全，无须预先知道最少步数 |
| 同时给出一个已经核验的解，其步数等于所有数字块到目标位置的曼哈顿距离之和 $M$ | PP 完全，即使空格起初就在目标位置，且每个数字块到目标位置的距离都不超过两步 |
| 已知两个恰用 $M$ 步的解，一个经过指定边，另一个避开指定边 | PP 完全。即使经过指定边的最短解所占比例在 $1/4$ 与 $3/4$ 之间，困难性仍成立 |
| 在判定是否过半的同时，还要核验给出的最少步数，或对给定的移动序列作最优性判定 | PP 完全，给出的步数或解不符合要求时拒绝 |
| 计算经过指定边且恰用 $M$ 步的解的个数，或在已知一个 $M$ 步解时，计算经过指定边的最短解的个数 | 在保数归约下 #P 完全 |
| 只给出初始局面，统计经过指定边的最短解有多少个 | #P 困难。本文未证明一般情形属于 #P |

给出的解也计入最短解总数。每步都使曼哈顿距离之和增加或减少一，因此任何恰用 $M$ 步的解都必定是最短解。若输入直接给出了最少步数，并且保证这个数值正确，也可以在这一前提下用 #P 计数过程统计经过指定边的最短解个数。

归约采用[配套论文](../paper-excess/paper-zh.pdf)的定理 22。设一个有序与非电路有 $v$ 个输入位、$q$ 个门，恰好接受 $N$ 种输入。由它构造的数字华容道网格边长为 $136(16v+37q+31)+123$。每种输入对应一个最短解，因而共有 $2^v$ 个最短解，其中恰有 $N$ 个经过指定横边。以单个双输入与非门为例，输入为 00、01、10 时，空格经过横边，输入为 11 时则经过竖边。若要同时给出两类解各一个，只需增加两个输入位和四个门。此时共有 $4\cdot2^v$ 个最短解，其中 $2^v+2N$ 个经过横边。

证明判定问题属于 PP 时，我们采用 [Parberry 给出的立方上界](https://ianparberry.com/pubs/saml.pdf)来确定可解局面的步数上限。将不同步数下的两类解数编码成两个整数，步数越少，对应的数位越高。这样，最少步数对应的数位就决定了比较结果，两类最短解数量相等时也能正确拒绝。步数上限为 $L$ 时，用来选择权重的字段只需 $4(L+1)^2$ 比特。证明和文献出处见[中文论文](paper-zh.pdf)、[论文源文件](paper-zh.tex)和[参考文献](references.bib)。

### Lean 形式化证明的范围

主证明的入口是 [MDBUnrestricted](../reduction/MDBUnrestricted.lean)。关于同时给出两类解的电路构造，见独立模块 [MDTwinMargin](../reduction/MDTwinMargin.lean)。

| 核验内容 | 模块与声明 |
| --- | --- |
| 空格的局部移动与指定无向边 | [MDBCorner](../reduction/MDBCorner.lean) · `MDCalls.RouteBook.raw_corner`、[MDBPassage](../reduction/MDBPassage.lean) · `MDBudget.Passage.read_mode` |
| 电路输入与最短解之间的双射，以及判断空格是否经过指定边的条件 | [MDBPoll](../reduction/MDBPoll.lean) · `MDBudget.Ballot.correspondence`、`complete`、`truth` |
| 多数判定、初始局面数组和给定的解 | [MDBVoters](../reduction/MDBVoters.lean) · `MDBudget.Ballot.majority`、[MDBPassageResult](../reduction/MDBPassageResult.lean) · `MDBudget.Ballot.delivered` |
| 数位比较、字段位数及补零规则 | [MDDigits](../reduction/MDDigits.lean) · `MDBudget.Digits.bounded`、[MDWeight](../reduction/MDWeight.lean) · `MDBudget.Weighted.capacity`、[MDWeightedWords](../reduction/MDWeightedWords.lean) · `MDBudget.Weighted.votes_ok` |
| 从实际空格位置出发的合法移动序列，以及给定步数的核验 | [MDBAnyBoard](../reduction/MDBAnyBoard.lean) · `MDBudget.AnyBoard.genuine`、[MDBUnrestricted](../reduction/MDBUnrestricted.lean) · `MDBudget.AnyBoard.verify_length`、`unrestricted` |
| 分别经过和避开指定边的两个已知解，以及精确计数和比例 | [MDTwinCircuit](../reduction/MDTwinCircuit.lean) · `MDFlow.Boolean.Twin.both`、[MDTwinMargin](../reduction/MDTwinMargin.lean) · `MDFlow.Boolean.Twin.tally`、`margin` |

一般情形的定理适用于任何格式正确的初始局面。它要求给定一个步数上限 $L$，保证局面可解时存在步数不超过该上限的解。核验程序从空格的实际位置出发，允许任意指定边的两个端点。Lean 证明涵盖组合构造、各步数下的解数、接受分支数和约定的操作次数。步数的立方上界、标准计算模型上的模拟和复杂性分类见论文中的数学论证。这里的操作次数不代表 Lean 求值器的实际运行时间。

### 复核方法

在本目录运行以下命令。前两条命令只用到 Python 3.11 或更高版本的标准库。程序还会核对官方样式文件的指纹。如果本目录缺少 `jmlr2e.sty`，请先按[构建说明](BUILD.md)取得指定版本。

~~~sh
python -B -X utf8 verify.py --demo
python -B -X utf8 verify.py
~~~

第一条命令枚举调用门的六种合法访问次序，并用公式核对单个与非门的例子，无须实际生成庞大的网格。它还进行了 34,425 次小规模步数与权重比较，并用 1,033 组参数检验同时给出两个解时的计数公式。第二条命令还将记录中的 SHA-256 指纹和模块导入顺序逐项与源码比对，并核对所列声明。这两个步骤都不重新编译 Lean。

如需从源码重新验证证明，请使用 Lean 4.8.0，并将其可执行文件所在目录加入 PATH，或在命令末尾用 `--lean PATH` 指定可执行文件的完整路径。

~~~sh
python -B -X utf8 verify.py --replay
~~~

[复核脚本](../reduction/check_hamming.py)在两个新建的空目录中分别从源码编译两个根模块，不依赖预先编译的模块缓存。四份 JSON 记录分别对应[一般局面的多数判定](../reduction/一般局面多数复核.json)、[同时给出两个解的电路构造](../reduction/两类已知解复核.json)、[显式归约](../reduction/最短解通过边复核.json)和[加权比较](../reduction/加权多数复核.json)。记录中列出了各模块的导入关系，以及对所核验的每项声明执行 `#print axioms` 得到的结果。允许使用的公理为 `propext`、`Quot.sound` 和 `Classical.choice`。后两份记录与主证明有重叠。

主证明及其依赖共 334 个模块，电路证明及其依赖共 41 个模块，合并去重后为 336 个。前者记录了 1,120 项声明，其中 647 项是定理。后者记录了 29 项声明，其中 15 项是定理。若只想复核加权比较涉及的四个模块，可运行 `python -B -X utf8 ../reduction/check_hamming.py --weights`。

若要复制复核所需的材料，请在解压后的本文目录中运行 `python -B -X utf8 verify.py --files`。输出的路径以本目录的上一级为起点。保留目录结构和文件的原始字节即可，无需复制 Lean 缓存。部分 Lean 源文件混用不同的换行符。若使用 Git，可在添加文件前在仓库根目录的 `.gitattributes` 中写入 `*.lean -text`，防止换行符自动转换。若只有本篇论文所在的目录，仍可运行 `--demo`。

### 排版和编译

[构建说明](BUILD.md)和[依赖清单](requirements.txt)列出了官方 JMLR 预印本样式、Tectonic 和 PDF 检查工具。准备好 TeX 缓存，安装宋体、黑体和楷体后，可执行以下命令。

~~~sh
python -B -X utf8 verify.py --demo --build --pdf
~~~

[第一次](recompile.log)和[第二次](recompile-2.log)离线编译均使用 Tectonic 0.17.0、Python 3.12.14、pypdf 6.21.4 和 pdfplumber 0.11.9。两次编译得到的英文 PDF 逐字节一致，中文 PDF 也逐字节一致。英文版共六页，中文版共五页，均通过版面检查，并已逐页查看。中文排版依赖本机安装的 Windows 字体。官方样式文件未经修改，工具的许可声明均予保留。使用这一预印本样式不表示与期刊存在隶属关系。
