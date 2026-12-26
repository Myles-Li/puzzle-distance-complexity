# Slow Metropolis search on nearly solved puzzles
# 数字华容道中近乎复原的局面与 Metropolis 搜索的时间下界

[English preprint](paper.pdf) · [中文论文](paper-zh.pdf) · [English source](paper.tex) · [中文源码](paper-zh.tex) · [Bibliography / 文献](references.bib)

## English

Each proposal chooses a uniform compass direction. A move that lowers the sum of Manhattan distances is accepted. A move that raises it is accepted with probability $z$. An illegal direction leaves the board unchanged. The blank is omitted from the score. Every proposal counts.

For every side with $L=\lfloor\log_2 n\rfloor\ge128$, the paper gives a family in which every tile is within one step of its goal. Every board admits an explicit solution of length at most $2816nr$, where $r=2\lfloor nL/2^{35}\rfloor$. Outside a fraction less than $4^{-r}$, the probability of reaching the goal within $2^{r/2}-1$ proposals is at most $2^{-r}$ simultaneously for **all fixed** $z$ chosen after inspecting the board. Independent restarts may change that choice. For a predetermined list of $Q$ nondecreasing schedules the exceptional fraction is at most $Q4^{-r}$.

This is a statement about a specified walk and a constructed family. It gives no numerical prediction for a 24-puzzle. General cooling schedules and feedback policies remain open here. Section 7 states the boundary between the finite Lean proofs and the probability interpretation.

## 中文

以数字华容道中各数字块到目标位置的曼哈顿距离之和为能量，不计空格。每次尝试等概率选择上、下、左、右四个方向之一。若移动能使能量减小，就接受该移动。若移动会使能量增加，则以概率 $z$ 接受。方向越界或移动被拒绝时，局面保持不变，尝试次数仍加一。

对满足 $L=\lfloor\log_2 n\rfloor\ge128$ 的每个边长，本文构造出一族可解局面，其中每个数字块与目标位置相距至多一格。令 $r=2\lfloor nL/2^{35}\rfloor$。对其中每个局面，都能显式构造出至多 $2816nr$ 步的解。除去比例不足 $4^{-r}$ 的例外局面，即使**先观察初始局面，再任意选定一个固定接受率** $z$，在 $2^{r/2}-1$ 次尝试内到达目标的概率也至多为 $2^{-r}$。每次从初始局面独立重启时可以重新选择接受率。若事先给定 $Q$ 个温度单调不减的方案，允许根据初始局面从中任选一个，例外局面的比例至多为 $Q4^{-r}$。

结论针对上述随机游走和文中构造的初始局面族，无法据此预测五阶数字华容道（24p）的实际求解时间。一般降温方案和根据当前局面调节温度的策略仍有待研究。第 7 节说明哪些结论已经用 Lean 在有限情形下验证，以及如何从这些结论得到相应的概率界。

## Verification / 复核

From the project root with Python 3.11+ and Lean 4.8.0. The small check uses the standard library and exact fractions to replay the figure, the three-cycle and short random histories. The last command checks the general proofs. For the PDF build see [BUILD.md](BUILD.md).

请在项目根目录运行以下命令，使用 Python 3.11 或更新版本及 Lean 4.8.0。第一条命令用 Python 标准库进行精确的有理数运算，复核图示、三循环例子和步数较少的随机游走。最后一条命令验证一般情形的形式化证明。重新编译 PDF 的方法见 [BUILD.md](BUILD.md)。

```sh
python -B -X utf8 check/heat.py
python -B -X utf8 check/editions.py paper-temperature
python -B -X utf8 check/lean_verify.py temperature --jobs 4
```

The two entry modules are `RiseMenu` and `HeatResetReal`. 复核证明时可从 `RiseMenu` 和 `HeatResetReal` 两个模块入手。
