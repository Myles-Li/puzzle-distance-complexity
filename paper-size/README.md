# Encoding the Worst-Case Distance of Two Permutation Puzzles

[English](#english) · [中文](#中文) · [Paper in English](paper.pdf) · [中文论文](paper-zh.pdf)

## English

What can two integers tell us about a puzzle? The input gives the side length $n$ and a move budget $k$. It contains no starting board. We ask whether **every position reachable from a fixed goal can be solved within $k$ moves**. Write $D(n)$ for the maximum distance to that goal.

We consider square boards with $n\ge2$. A sliding-tile move exchanges a numbered tile with the adjacent blank. The row-major goal has the blank at bottom right. An ordinary Loopover move shifts one complete row or column by one cell with wraparound. All $n^2$ tiles are distinct. The torus goal is in row-major order. Binary fields use canonical notation, including a single zero for $0$. Malformed inputs are rejected.

### Results

- **Unary side, unrestricted binary budget.** Inputs have the form `1^n#bin(k)`. The threshold is in $\Pi_2^{\mathrm P}$. At each input length $m$, it admits polynomial-time decoding with $O(\log m)$ advice bits. This uses the single cutoff at each side and polynomial growth of the distance. No monotonicity in $n$ is assumed.
- **Reductions to the unary-side threshold.** A polynomial-time reduction from Circuit-SAT using disjunctions of signed tests would yield a polynomial-time witness finder. The same holds for an adaptive reduction that visits only a constant number of different unary side lengths along the actual computation. General polynomial-time Turing hardness for NP would imply a collapse of the polynomial hierarchy.
- **Both fields binary.** The quantifier upper bound is $\Pi_2\mathrm E$ with singly exponential time. For one language in symmetric exponential time, any polynomial-time single-query reduction to either threshold must use distinct sides on all but constantly many inputs at each large length. The paper also gives bounds on adaptive and parallel query lengths.
- **Compact sliding puzzle.** For every fixed $0<\eta<1$, a single query satisfying $|D(n)-k|\ge n^{3-\eta}$ realizes a threshold on $m$ input bits with $O_\eta(m^2)$ symbols. Each output symbol is a constant or a copy of one input bit. Central thresholds require $\Omega_\eta(m^2)$ symbols even if complemented bits and a complemented answer are allowed.
- **Circuits.** For each prime $p$, the exact compact sliding threshold and its complement lie outside nonuniform $\mathrm{AC}^0[p]$. The promise version is complete for nonuniform $\mathrm{TC}^0$ under polynomial-size constant-depth $\mathrm{AC}^0$ reductions with promise-respecting query gates. The upper bound applies to the promise version. Uniform polynomial-time decidability of either exact threshold remains open.

### What the proofs cover

The [fixed-length verifier](../audit/GateWordAligned.lean) uses two actual bit strings. Its [underlying verifier](../models/GateWordFinal.lean) counts instruction slots, move calls and grid operations. The paper explains the translation to multitape time. The [query-counting proof](../audit/QueryPacking.lean) assumes range avoidance. The paper invokes [Li's theorem](https://arxiv.org/abs/2310.17762) and gives the circuit compilation argument.

The [quadratic projection](../audit/SqActual.lean) uses the local bound in [FreightFinal](../models/FreightFinal.lean), where the distance differs from $n^3$ by $O(n^{5/2})$. This suffices for the reduction at every stated $\eta$. The [local matching lower bound](../audit/SqLower.lean) also uses it for $0<\eta<1/2$. For $1/2\le\eta<1$, the promise circuit upper bound and the matching length lower bound use the finer [pair bound](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean#L372-L384). We independently [rebuilt and replayed the 56 project modules](../checks/external-pair-check-en.md) with Lean 4.33.1 and the official mathlib cache. An additional attempt to replay the entire dependency closure from scratch timed out without a verdict. The circuit lower bound uses Smolensky's theorem. See the [bibliography](references.bib).

### Reproduction

Run these commands at the repository root, or in the top directory of the extracted package containing `check` and `paper-size`. Use Python 3.11 or newer and Lean 4.8.0. The [verifier](../check/lean_verify.py) compiles the [selected targets](../check/targets.json) in a fresh directory without mathlib. The last command checks labels, cross-references and citations in the two editions.

~~~sh
python -B -X utf8 check/lean_verify.py --list
python -B -X utf8 check/lean_verify.py size gateword aligned square --lean lean --jobs 1 --report size-check.json
python -B -X utf8 check/editions.py paper-size
~~~

The [English source](paper.tex) and [Chinese source](paper-zh.tex) use the official JMLR preprint style with no author listed. Follow [BUILD.md](BUILD.md) for the pinned style file and Tectonic. Chinese typesetting uses SimSun, SimHei and KaiTi. Run the following inside `paper-size`, then inspect all pages. The two editions have 18 and 17 pages, respectively.

~~~sh
python -m pip install -r requirements.txt
python -B build.py paper.tex
python -B check_pdf.py paper.pdf
python -B build.py paper-zh.tex
python -B check_pdf.py paper-zh.pdf
~~~

## 中文

### 数字华容道与普通 Loopover 的最坏距离判定

输入只给出边长 $n$ 和步数上限 $k$，没有给出具体的初始局面。**从固定的目标局面出发，能到达的每个局面是否都能在 $k$ 步内复原？** 记这些局面到目标局面的最短距离的最大值为 $D(n)$，称为最坏距离。

两种问题都采用边长为 $n\ge2$ 的正方形网格。数字华容道每步将空格与一个共边的数字块交换。目标局面中，数字块按行依次排列，空格在右下角。普通 Loopover 的 $n^2$ 个数字块编号互不相同，每步将任意一行或一列循环平移一格，目标局面也按行依次排列。二进制编码不能有多余的前导零，零写成单个 $0$。格式不合法的输入直接被拒绝。

### 主要结果

- **边长用一元编码，步数上限用二进制编码且位数不限**。输入形如 `1^n#bin(k)`。判定问题属于 $\Pi_2^{\mathrm P}$。对每个输入长度 $m$，只需 $O(\log m)$ 位建议就能在多项式时间内完成判定。证明只用到最坏距离的多项式增长阶和每个边长只对应一个阈值这两个性质，无须假定最坏距离随 $n$ 单调。
- **归约到一元边长、二进制上限的阈值判定。** 若在多项式时间内对电路可满足性问题进行归约，每项可选一个阈值判定或其否定，再对各项取析取，就能在多项式时间内为可满足电路找到满足赋值。对于自适应归约，若预言机正确回答时只查询常数种不同的边长，且边长采用一元编码，同一结论成立。若问题在一般多项式时间图灵归约下是 NP 困难的，则多项式层级坍缩。
- **两个整数均用二进制编码**。量词结构给出的上界是单指数时间类 $\Pi_2\mathrm E$。存在一个对称指数时间语言，具有以下性质。对于数字华容道或普通 Loopover，若多项式时间算法至多查询一次 $D(n)\le k$ 是否成立就能判定该语言，其中 $n,k$ 都用二进制表示，那么对每个充分大的输入长度，除去至多常数个输入后，其余输入所查询的边长两两不同。论文还给出了自适应查询及并行查询的长度界。
- **数字华容道的间隙承诺问题**。当两个整数都用二进制编码时，对任意固定的 $0<\eta<1$，只作一次满足 $|D(n)-k|\ge n^{3-\eta}$ 的查询，就能检验 $m$ 位输入中一的个数能否控制在指定门限以内。查询总长为 $O_\eta(m^2)$ 个符号，每个符号都是常量或某个输入位的副本。当门限接近输入长度的一半时，即使允许对输入位和最终结果取反，也至少需要 $\Omega_\eta(m^2)$ 个符号。
- **电路复杂度**。对任一素数 $p$，两个整数都用二进制编码时，数字华容道的精确判定语言及其补语言均不属于非一致 $\mathrm{AC}^0[p]$。若采用多项式规模的常深 $\mathrm{AC}^0$ 电路归约，且所有查询门的输入均满足承诺，则间隙承诺问题对非一致 $\mathrm{TC}^0$ 是完全的。这一电路上界仅适用于承诺问题。对数字华容道和普通 Loopover，能否在多项式时间内作出精确判定仍是开放问题。

### 证明范围

[定长验证器](../audit/GateWordAligned.lean)用两段比特串表示从目标局面出发和返回目标局面的移动序列。[底层验证器](../models/GateWordFinal.lean)统计指令所占位置、执行移动的次数和网格操作次数。正文解释怎样把这些计数换算成多带图灵机的运行时间。[查询计数证明](../audit/QueryPacking.lean)假设选定的串不在解码电路的输出集合中。正文引用了 [Li 的定理](https://arxiv.org/abs/2310.17762)，并论证如何从程序构造相应电路。

[二次长度投影](../audit/SqActual.lean)使用 [FreightFinal](../models/FreightFinal.lean) 给出的本地估计，最坏距离与 $n^3$ 相差 $O(n^{5/2})$。这足以证明上述全部 $\eta$ 范围内的归约。当 $0<\eta<1/2$ 时，[本地的投影长度下界](../audit/SqLower.lean)也只需这一估计。当 $1/2\le\eta<1$ 时，承诺问题的电路上界和与构造相匹配的长度下界还用到了更精确的 [pair_bound](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean#L372-L384)。我们另用 Lean 4.33.1 和官方 mathlib 缓存，[重新编译了该项目所需的 56 个模块，并在各自的导入环境中逐一重放了证明](../checks/external-pair-check.md)。另一次核验从空环境开始，尝试重放全部依赖，因达到本地时限而未获结论。电路下界使用 Smolensky 定理，见[参考文献](references.bib)。

### 如何复核

请在仓库根目录或解压后同时含 `check` 和 `paper-size` 的顶层目录执行以下命令。需要 Python 3.11 或更新版本，以及 Lean 4.8.0。[验证脚本](../check/lean_verify.py)在新目录中编译[选定的模块](../check/targets.json)，无需 mathlib。最后一条命令核对两版的标签、交叉引用和引文。

~~~sh
python -B -X utf8 check/lean_verify.py --list
python -B -X utf8 check/lean_verify.py size gateword aligned square --lean lean --jobs 1 --report size-check.json
python -B -X utf8 check/editions.py paper-size
~~~


[英文源稿](paper.tex)和[中文源稿](paper-zh.tex)均采用 JMLR 官方预印本样式，不列作者。请依照 [BUILD.md](BUILD.md) 准备指定版本的样式文件和 Tectonic。中文排版使用 SimSun、SimHei 和 KaiTi。在 `paper-size` 内执行以下命令后，请逐页查看生成的 PDF。英文版共 18 页，中文版共 17 页。

~~~sh
python -m pip install -r requirements.txt
python -B build.py paper.tex
python -B check_pdf.py paper.pdf
python -B build.py paper-zh.tex
python -B check_pdf.py paper-zh.pdf
~~~
