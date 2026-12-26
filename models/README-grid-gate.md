# Fixed-goal thresholds from move words · 用移动序列核验固定目标下的步数上限

[English](#english) · [中文](#中文)

## English

The input contains only the side $n$ and a binary budget $k$. Can **every board reachable from the fixed goal** return to it in at most $k$ unit moves? The ordinary sliding puzzle starts with a row-major goal and the blank in the lower-right corner. Loopover moves one row or column by one position per turn.

[GateWordFinal.lean](GateWordFinal.lean) connects this question to a verifier on two bit strings. Its 25 executable checks exercise the verifier. The proof for all sizes uses the following steps.

1. [PuzzleSizes](../audit/PuzzleSizes.lean) gives upper bounds $B(n)=2^{64}n^3$ for sliding tiles and $B(n)=2^{11}n^2$ for Loopover. Reversibility ensures that words of at most $B(n)$ moves from the goal reach every relevant board. [Slide](GateWordSlide.lean) and [Loop](GateWordLoop.lean) prove both directions between their actual move relations and executable words.
2. [Bits](GateWordBits.lean) uses two direction bits followed by a zero-based line number of width $\lfloor\log_2 n\rfloor+1$. Sliding tiles reserve line number zero. [Play](GateWordPlay.lean) first performs the universal scramble, then the existential return word. An invalid main input is rejected. An illegal scramble passes that test automatically. For a legal scramble the return word must be legal, use at most $\min(k,B(n))$ moves and restore the entire goal.
3. [Verify](GateWordVerify.lean) and [Cost](GateWordCost.lean) supply the length and work bounds. For a unary side and main input length $m$, each quantified word has at most $(m+3)B(m)$ bits. The verifier decodes at most $2B(m)$ instruction slots and calls the move function at most $2B(m)$ times. The table cost counts records and cell updates. For a binary side the common bit bound is $2^{66+4m}$ and the table cost is at most $2^{69+5m}$. These are upper bounds. The two quantifiers alone do not establish hardness.

### What the 25 checks cover

The numbers follow the [source order](GateWordFinal.lean#L59-L83). Most tests use a $3\times3$ board. For example, the four-bit sliding word 0000 moves the blank up. With budget one, 0100 returns it home. With budget zero the same reply fails. The checks evaluate individual word pairs. The universal statement is proved separately.

| Checks | Cases |
|---|---|
| 1–4 | Sliding back to the goal, a legal wrong reply, zero budget, an already restored scramble |
| 5–8 | Off-board move, incomplete instruction on either side, reserved line number |
| 9–10 | Side below two and empty input |
| 11–16 | Row and column inverses, their order, and a return over budget |
| 17–18 | An out-of-range line number on the universal or existential side |
| 19–21 | Binary side, zero budget and a budget with an illegal leading zero |
| 22–25 | Four calls on a successful replay, early stopping, and the distinction between slots read and moves attempted |

### Rebuild

Run from the repository root with Python 3.11 or later and Lean 4.8.0. Listing the 41 source modules needs only Python. The second command also runs the checks and verifies the five declarations in the [gateword target](../check/targets.json). Use `--lean PATH` if needed.

~~~sh
python -B -X utf8 check/lean_verify.py gateword --list
python -B -X utf8 check/lean_verify.py gateword --jobs 4 --report gateword.json
~~~

Under `SizeGate.Word`, `slides` and `loops` specialize the unary statement. `tight` uses the actual parsed side and budget. `unary_gate` and `binary_gate` combine semantic equivalence with the corresponding cost bounds.

## 中文

输入只给出网格边长 $n$ 和用二进制表示的步数上限 $k$。**从目标局面出发能到达的每个局面，是否都能在 $k$ 步内复原？** 数字华容道的目标局面中，数字从左到右、从上到下依次递增，右下角为空格。普通 Loopover 每步将一行或一列循环移动一格。

[GateWordFinal.lean](GateWordFinal.lean) 证明，可以用两段二进制编码的移动序列来核验这个问题。25 个可执行的检验用来测试核验程序。适用于任意边长的证明分为三步。

1. [PuzzleSizes](../audit/PuzzleSizes.lean) 分别给出数字华容道的复原步数上界 $B(n)=2^{64}n^3$ 和普通 Loopover 的上界 $B(n)=2^{11}n^2$。每步移动都可逆，因此从目标局面出发，用至多 $B(n)$ 步就能到达任意可达局面。[数字华容道](GateWordSlide.lean) 和 [普通 Loopover](GateWordLoop.lean) 两个模块分别证明，按规则进行的移动和程序执行的指令序列能够双向转换。
2. [Bits](GateWordBits.lean) 用两个比特表示方向，后接 $\lfloor\log_2 n\rfloor+1$ 位的行号或列号，编号从零开始。数字华容道只允许编号零。[Play](GateWordPlay.lean) 先执行全称量词指定的打乱序列，再执行存在量词指定的复原序列。边长或步数上限的输入格式不合法时，程序直接拒绝。打乱序列不合法时，该项检验自动通过。若打乱序列合法，则复原序列也必须合法，步数至多为 $\min(k,B(n))$，且执行后必须回到目标局面。
3. [Verify](GateWordVerify.lean) 和 [Cost](GateWordCost.lean) 给出编码长度和工作量上界。若边长用一元编码，主输入长度为 $m$，则两个量词所涉及的序列各自至多占 $(m+3)B(m)$ 位。核验程序最多解码 $2B(m)$ 个指令位置，调用单步移动函数至多 $2B(m)$ 次。表操作次数按记录读写和逐格更新计算。若边长改用二进制编码，则两段序列各自至多占 $2^{66+4m}$ 位，表操作次数至多为 $2^{69+5m}$。这些结论给出复杂度上界，单凭两个量词不能推出困难性。

### 25 个检验分别覆盖什么

检验按[源码中的顺序](GateWordFinal.lean#L59-L83)编号。多数检验使用 $3\times3$ 的网格。例如，在数字华容道中，指令 0000 使空格向上移动一步。步数上限为一时，指令 0100 可以将空格移回原位。上限为零时，同一条复原指令就不能通过检验。每个检验只验证一对给定的移动序列，涉及所有序列的命题另有证明。

| 编号 | 检验内容 |
|---|---|
| 1–4 | 数字华容道复原成功、移动合法但未能复原、步数上限为零、打乱后已回到目标局面 |
| 5–8 | 空格越界、打乱或复原指令残缺、数字华容道使用了非零编号 |
| 9–10 | 边长小于二、输入为空 |
| 11–16 | 行和列的逆操作、撤销移动的次序、复原所需步数超出上限 |
| 17–18 | 打乱或复原时指定的行号或列号越界 |
| 19–21 | 边长用二进制编码、步数上限为零、步数上限的编码含非法前导零 |
| 22–25 | 成功复原时的四次函数调用、提前停止，以及已读指令位置数与实际尝试移动的步数之别 |

### 复核方法

在仓库根目录下运行以下命令，使用 Python 3.11 或更新版本和 Lean 4.8.0。第一条命令只需 Python 即可列出 41 个源码模块。第二条命令还会运行检验，并核查 [gateword 清单](../check/targets.json)中的五项声明。若系统找不到 Lean，可追加 `--lean PATH` 指定可执行文件的路径。

~~~sh
python -B -X utf8 check/lean_verify.py gateword --list
python -B -X utf8 check/lean_verify.py gateword --jobs 4 --report gateword.json
~~~

在 `SizeGate.Word` 命名空间中，`slides` 和 `loops` 分别给出两类问题在边长采用一元编码时的结论。`tight` 直接使用从输入中读出的实际边长和步数上限。`unary_gate` 和 `binary_gate` 分别针对一元和二进制边长，同时证明核验条件与原问题等价，并给出相应的工作量上界。
