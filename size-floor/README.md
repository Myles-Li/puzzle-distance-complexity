# Worst-case distance certificates / 最坏距离的三组证明

**English** · One move slides a tile into the blank or cyclically shifts a whole row or column of Loopover by one place.

1. All solvable positions are within K moves of the goal exactly when no shortest distance equals K + 1. For sliding tiles and K > 0, an equivalent test is whether every walk of length K + 1 from the goal admits another walk of length K − 1 to the same endpoint. See [LastLayer](LastLayer.lean) and [LastParity](LastParity.lean).
2. For sliding tiles of side n ≥ 3, the half-turn gives D(n) ≥ n³ + n² − 2n − 2 > n³. Ben Whitmore recorded the first bound in [OEIS A087725](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087725.seq). Parity along each axis raises the bound by two when n ≡ 1 (mod 4). At n = 5 the half-turn has Manhattan sum 112 and needs at least 140 moves. See [Floor](Floor.lean) and [Parity](Parity.lean).
3. Fix a set H of complete positions before seeing the input. Every solvable start must reach some member of H within r moves. Removing duplicates preserves coverage. The table bounds the number of distinct positions. We do not claim tight bounds, a minimum number of bytes or a minimum run time.

| Game / 游戏 | r | Starts per member, at most / 每项至多覆盖 | Distinct members, at least / 至少所需不同局面 |
|---|---:|---:|---:|
| 24-puzzle / 五阶数字华容道 | 20 | 110,135,993 | 70,418,441,877,266,164 |
| 5 × 5 Loopover | 10 | 591,542,609,417 | 13,110,813,825,076 |

**中文** · 数字华容道每步将一个相邻的数字块滑入空格。普通 Loopover 每步将一整行或一整列循环平移一格。

1. K 步足够复原全部可解局面，当且仅当没有局面恰好需要 K + 1 步。对数字华容道，若 K > 0，这又等价于从目标出发走 K + 1 步能到达的每一个终点，也能恰好走 K − 1 步到达。
2. 数字华容道在每个 n ≥ 3 上均有 D(n) ≥ n³ + n² − 2n − 2 > n³。前一条下界见 [Ben Whitmore 的记录](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087725.seq)。分别检查横、纵移动次数的奇偶性，能在 n 除以 4 余 1 时再增加两步。五阶半转局面的曼哈顿估计为 112，最短距离至少为 140。这里没有确定它的精确距离或五阶上帝之数。
3. 预先固定一组完整局面 H，要求每个可解的初始局面都能在 r 步以内到达其中之一。删去重复项仍然满足要求。上表给出 H 所需局面数的下界。它不表示有这么多项就一定够用，也不能直接换算成压缩后的字节数或计算时间。

[TileBall](TileBall.lean) · [ShiftBallForm](ShiftBallForm.lean) · [ShiftBall](ShiftBall.lean) · [CoverCases](CoverCases.lean)

[CoverSets](CoverSets.lean) proves `Coverage.tilesSet` and `Coverage.loopsSet` for arbitrary sets, without requiring an explicit list or a membership algorithm. 即使通过一条规则定义集合，仍须有这么多个互不相同的成员。 这两个结论使用各自游戏的移动规则，强于单凭每步选择数得到的界。若只取标准目标，能否在 r 步内覆盖全部可解局面就等价于 D(5) ≤ r。

## Verification / 复核

Run [counts.py](counts.py) with Python 3.11 or later for an independent check of the arithmetic. To verify the proofs, use Lean 4.8.0. 第一条只复算两组覆盖界的算术，第二条检查正式证明。 Run in the directory containing this file. 在本文件所在目录运行下列命令，必要时用 `--lean` 指定可执行文件。可用 `--report` 指定一个尚不存在的文件保存本次回执。

```text
python -B -X utf8 counts.py
python -B -X utf8 verify.py --jobs 4
```

The checker verifies file digests, recompiles 23 modules and 61 shared dependencies in a fresh directory at trust level 0, and compares 55 selected declarations and their axiom lists with [the reference](reference.json). The standalone archive includes the dependencies in `sources/`. The combined archive reuses the project tree. See [inputs](inputs.json) for the exact scope.

复核器先核对文件指纹，再在空目录中以信任级别 0 编译 23 个新增模块和 61 个共用模块，并把 55 项指定声明及其公理依赖与[随附回执](reference.json)比对。独立包自带依赖，合并包复用上级目录中的源码。[输入清单](inputs.json)列出了具体范围。
