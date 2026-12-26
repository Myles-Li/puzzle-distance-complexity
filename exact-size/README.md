# Intermediate positions and candidate sets · 中间局面与候选集合

[English](#english) · [中文](#中文) · [Proof inventory / 证明索引](../PROOFS.md) · [Disclaimer / 研究说明](../DISCLAIMER.md)

## English

### What if the routes are chosen first?

Fix the standard goal. For each solvable starting position, choose any legal route and record a position reached in at most $r$ moves. Different starts may use different rules and stopping times. For a complete solution we can record the position at move $r$, or the goal if the route ends earlier. Count distinct records across **all** starts.

| Puzzle | $r$ | Starts per record, at most | Distinct records, at least |
|---|---:|---:|---:|
| 24-puzzle | 20 | 110,135,993 | 70,418,441,877,266,164 |
| Ordinary 5 × 5 Loopover | 10 | 591,542,609,417 | 13,110,813,825,076 |

These are corollaries of the [covering bounds](../size-floor/README.md). Reverse the first part of a route. Each record can arise from at most the number of starts within $r$ moves of it. Divide the lower bound $25!/2$ on the number of starts by the corresponding upper bound in the third column and round up. The argument applies even when no list was fixed in advance. It counts distinct positions across all inputs. A method that reasons about many positions at once need not enumerate them.

If every solvable start is within $r+s$ moves of the goal, cutting a solution as above leaves at most $s$ moves. The goal therefore has at least the indicated number of positions within distance $s$. Cardinality alone does not guarantee coverage. [Residual.lean](main/Residual.lean) proves the path decomposition and both specializations. See `chosenTiles` and `chosenLoops` for the image of a choice function, and `tiles` and `loops` for the goal neighborhoods.

### A conditional counting test

For a fixed side, let $d(x)$ be the distance of a solvable position from the goal and let $D$ be the maximum. For each nonnegative integer $k$, consider a set $B_k$ of solvable positions. Assume that every $k<D$ has a witness $x$ in $B_k$ with $d(x)>k$, and that $|B_D|$ is at most some known integer $q$. Put $C_k=\{x\in B_k:d(x)\le k\}$. Ask whether each set contains at least $j$ elements, for $j=1,\ldots,q+1$.

Accept $k$ when $|B_k|\le q$ and the two lists of answers agree. In that case $C_k=B_k$, since one is a subset of the other and the sizes agree. Every $k<D$ fails, and $D$ passes. Thus $D$ is the **first** passing value. No monotonicity is needed. The question of finding suitable candidate sets efficiently remains separate.

[Shortlists.lean](main/Shortlists.lean) proves this finite implication for lists. To apply it to sets, list each position once. The file assumes a bound on the true distances, a witness below the true maximum and a size bound at that maximum. It gives no efficient membership procedure or general time lower bound.

## 中文

### 先选路线，再统计中间局面

固定标准目标。对每个可解起点分别选一条合法路线，在至多 $r$ 步时记下所处局面。不同起点可以用不同规则，在不同时刻记录。如果选择的是完整复原路线，就在第 $r$ 步记录，提前复原的记下目标。上表统计的是**全部起点合起来**产生的不同局面数。

这是[覆盖下界](../size-floor/README.md)的直接推论。把每条路线的前段倒过来走，就能从记录的局面回到起点。因此，每个记录对应的不同起点数至多为表中第三列所示的数。把可解起点数下界 $25!/2$ 除以该数，再向上取整，就得到第四列。这个推论无需预先选定一张表。若能用统一规律同时处理大量局面，就未必需要逐项枚举。

如果每个可解起点都能在 $r+s$ 步内复原，在上述时刻截断一条满足上限的解，剩余部分至多有 $s$ 步。因此，距离目标至多 $s$ 步的局面数至少要达到表中对应的下界。仅凭数量够多，不能反推所有起点都能接上这些局面。[Residual.lean](main/Residual.lean) 中的 `chosenTiles` 与 `chosenLoops` 证明各起点选路后能留下多少种不同局面，`tiles` 与 `loops` 证明目标附近的局面数下界。

### 有条件的计数判据

固定边长，记可解局面 $x$ 离目标的最短距离为 $d(x)$，最大值为 $D$。对每个非负整数 $k$，取一组可解局面 $B_k$。要求每当 $k<D$ 时，$B_k$ 都包含至少一个需要超过 $k$ 步的局面。另假设真值处 $|B_D|\le q$，其中 $q$ 是已知非负整数。令 $C_k$ 包含 $B_k$ 中能在 $k$ 步内复原的局面。对两个集合各自询问元素个数是否至少为 $j$，依次取 $j=1,\ldots,q+1$。

若 $|B_k|\le q$ 且两组答案逐项相同，便让 $k$ 通过。此时两个集合大小相等，又有包含关系，因此它们相同。每个 $k<D$ 都无法通过，$D$ 一定通过，所以**第一个通过的值就是 $D$**。不要求候选集合随上限单调变化。

[Shortlists.lean](main/Shortlists.lean) 用列表证明了有限计数中的这一步。用于集合时，每个局面只列一次。能否高效找到符合前提的候选集合或回答这些计数问题，需要另外证明。这个判据没有给出求精确值的一般高效算法或运行时间下界。

## Verification · 复核

Run from the repository root with Python 3.11+ and Lean 4.8.0. The first command checks arithmetic and small finite examples. The second checks 67 selected declarations including 55 from the preceding supplement, then compares the result with the [reference run](checks/rebuild.json). The final command checks all three supplements, including private lemmas.

请在仓库根目录执行。第一条复算数字并检查小规模情形。第二条从源码复编并比对 67 项选定声明，其中 55 项来自前一份补充。第三条合并核查三份补充的全部显式定理及私有引理。

~~~sh
python -B -X utf8 exact-size/check.py
python -B -X utf8 exact-size/verify.py --jobs 4
python -B -X utf8 check/supplements.py --jobs 4
~~~

