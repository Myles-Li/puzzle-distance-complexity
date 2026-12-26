# Charging for the reduction in the God’s number argument
# 上帝之数的归约究竟要调用多少次？

[English](#english) · [中文](#中文) · [Lean](TransferAudit.lean) · [Verification / 复核](verify.py) · [Record / 记录](reference.json)

## English

The size-only question asks whether every solvable position of side length $n$ can be solved in at most $K$ moves. The side is in unary. The budget is a canonical binary number. This supplement to the size paper audits the calls to a **hypothetical** reduction from Boolean circuit satisfiability. It adds one source module with 16 explicit theorems to 55 unchanged dependencies from the main project. It contains no additional paper.

1. Suppose a function $f$ maps each circuit $B$ to a string accepted by this question exactly when $B$ is satisfiable. If $f$ is available, an algorithm can use it to recover an assignment without consulting any God’s number. It splits the next variable, groups candidates by side, and keeps one with the largest budget per side. The monotonicity of the answer in the budget makes this safe.
2. For an input circuit with $v$ variables and encoded size $m$, let $L$ bound the length of each output of $f$ on circuits of size at most $m$. The algorithm makes at most $v(8L+4)$ calls. Every argument has size at most $m$. The log records repeated calls separately.
3. More precisely, take a nonnegative-coefficient integer polynomial $p$ and set $L=p(m)$. Suppose each output length is at most the charge assigned to that call, and each charge is bounded by $p$ evaluated at the size of its argument. The following expression bounds the internal record count, the sum of the individual charges and the length of a final answer code, combined.

$$v(72L^2+136L+52)+4L+74.$$

See `calls_spec`, `quadratic`, `search_bill` and `from_game`. The first component of the instrumented computation agrees with the original procedure by `layers_spec` and `run_spec`. Internal records count operations on lists and other data. Converting this bound to bit operations still uses the paper’s argument about the implementation of these operations. The user-supplied charge function must independently bound the cost of the chosen reduction for a running-time application. The proof does not provide such a reduction.

**Why length alone is insufficient.** Given a correct SAT decision procedure, two fixed valid strings suffice to reduce SAT to either game. One uses side two and budget zero. The other uses side two and a deliberately loose budget of $2^{67}$. This common upper bound follows from the proved growth estimates. It has no claim to optimality. Each string has at most 71 symbols, including the separator. The example `short_output` uses a particular procedure that visits all $2^v$ assignments. Its output is short for every input. Its work can be exponential. This example concerns that particular implementation.

The type `Karp` in this development expresses preservation of the yes/no answer. Its definition does not impose a time bound. The time hypothesis must be checked separately. The statements above leave open the existence of a polynomial-time reduction, the polynomial-time solvability of the size-only problem, and whether P equals NP.

## 中文

只给边长和步数，问所有可解局面是否都能在规定步数内复原。用连续的 $n$ 个符号写出边长 $n$，步数用没有多余前导零的二进制数表示。这里补充复核上帝之数论文中一项条件结论。重点是求解算法怎样使用假设中的归约程序，以及这部分工作量怎样计算。

假设有一个程序 $f$，输入一份布尔电路，就输出一道上帝之数的判断题。电路存在一种输入使它输出真，当且仅当转换后那道题的答案是“是”。这个要求必须对每份电路成立。要处理一个有 $v$ 个变量的电路，可以先令第一个变量分别取假和真，得到两个规模更小的电路。对它们调用 $f$，就得到两道判断题。以后每一轮都给下一个变量赋值，再重复这个过程。

**怎样删去多余的候选？** 对同一个边长，只保留步数上限最大的一个候选。假如删掉的某个候选可以满足，较宽松的步数上限也一定够用，所以保留下来的那个候选也可以满足。保留的候选本来就在原列表中。在所有变量都确定后，直接检查剩下的赋值是否使电路输出真。整个过程都不需要查询上帝之数。

这次的补充证明把每次调用 $f$ 的输入依次记录下来。即使同一个电路被送进去两次，也按两次计费。

* 设最初电路的编码长度为 $m$。每次调用处理的电路长度都不超过 $m$。
* 若大小不超过 $m$ 的电路经 $f$ 转换后的输出最多有 $L$ 个符号，归约的调用次数就不超过 $v(8L+4)$。
* 再假设每次调用的费用至少够写出输出，且至多为一个固定非负整系数多项式 $p$ 在该次输入长度处的值。令 $L=p(m)$。把原筛选程序处理的记录数、所有归约调用的费用和最后写一个固定答案所用的符号数加起来，上界为

$$v(72L^2+136L+52)+4L+74.$$

这几步分别见 [Lean 源码](TransferAudit.lean)中的 `calls_spec`、`quadratic`、`search_bill` 和 `from_game`。`layers_spec` 与 `run_spec` 证明了加上调用记录后，原程序的候选列表、返回结果和内部计数保持不变。内部记录有时代表一次列表操作。将它们换算成逐位操作所需的时间，还要用论文中的论证。若要根据这个式子估计运行时间，还必须另行证明所选的费用确实覆盖了归约的计算成本。

**为什么不能只看输出长度？** 给定任何一个正确的电路可满足性判定程序，把它的判断结果改写成两道固定题中的一道就行。两题都用二阶。答案为“否”时给零步。答案为“是”时给 $2^{67}$ 步，这只是直接套用两种游戏已有上界所得的宽松数值。二进制写这个数需要 68 个符号，另加两个边长符号和一个分隔符，总共 71 个。这个数与二阶的真实最少步数没有直接关系。

`short_output` 选了一个最简单的判定程序。它把 $2^v$ 种赋值全部检查一遍，再给出那两个固定答案之一。Lean 同时检查了它输出的正确性、长度上界和检查过的赋值数。这说明转换结果可以很短，生成这份结果的程序仍然可能很慢。这只是在分析此处写出的程序。

源码中的 `Karp` 表达转换前后的答案一致。时间条件单独列出。本补充没有证明存在这样的多项式时间归约，没有判定上帝之数问题是否属于 P，也没有证明 P 与 NP 相等或不等。

## Reproduce · 独立复核

Use Python 3.11 or later and Lean 4.8.0 with its bundled Init library. Run from the extracted directory. To specify your compiler, append `--lean PATH`. A new JSON record can be saved by adding `--report new.json`.

用 Python 3.11 或更高版本、Lean 4.8.0 和自带的 Init 库。在解压后的目录中执行下面的命令。可以用 `--lean 路径` 指定编译器，或用 `--report new.json` 另存本次核验记录。

~~~sh
python -B -X utf8 verify.py --jobs 4
~~~

The script checks the hashes, compiles 56 modules in a fresh directory, queries all 16 new theorems twice and compares the result with [the original record](reference.json). Only `propext`, `Quot.sound` and `Classical.choice` are permitted as axiom dependencies. The 55 reused modules overlap with the 1,940 modules in the main package. They must not be added to that total a second time.

程序先核对指纹，再在全新目录中编译 56 个模块，对新增的 16 条定理分别在原模块和导入环境中核对公理依赖，并与[首轮记录](reference.json)比对。允许的公理只有命题外延、商类型健全性和经典选择。复用的 55 个模块都已包含在主包的 1,940 个模块内。新增部分为一份源文件。

Original program and Lean code / 原创程序与 Lean 源码　[MIT](LICENSE). Original text / 原创文字　[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Version 1.0, 2026.

