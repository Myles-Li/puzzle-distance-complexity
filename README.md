# Puzzle distances and the cost of proving optimality

**English** · [简体中文](README.zh-CN.md)

[Papers](#papers) · [Verification](#reproduce) · [Proof index](PROOFS.md) · [Research report in Chinese](研究报告.md) · [Licenses](#licenses)

> **Independent preprints · [Research status and disclaimer](DISCLAIMER.md#english)**
>
> AI systems contributed to this research. It has not undergone external peer review. Lean checked the formal proofs in this release. The papers also contain arguments that require human review.

**Can every start be solved within the limit?** Given one board, deciding whether the move limit suffices is NP-complete. Given a legal solution, deciding whether it is shortest is coNP-complete. When the input contains only the side length in unary and the limit in binary, the threshold for the worst distance belongs to Π₂ᴾ. Proving NP-hardness for this last problem under polynomial-time many-one reductions would prove P = NP.

**Independent checks** · [16 vs 14 moves](check/segments.py) · [Two tables](check/four_boards.py) · [65-move replay](check/replay.html) (open locally)

## How the input changes the question

We study square boards of growing side length. A sliding move exchanges a numbered tile with the neighboring blank. In ordinary Loopover a move rotates one whole row or column by one cell. Both targets are in row-major order. The sliding blank ends at bottom right. The side alone fixes the goal in both models.

| Input | Question | Result for both puzzles |
|---|---|---|
| One board and a budget | Does some solution fit? | NP-complete |
| One board and a legal solution | Is it shortest? | coNP-complete, even with every proper segment shortest and the possible saving limited to two moves |
| One board and a number | Is the exact distance equal to it? | DP-complete |
| One board and a proposed first move | Can a shortest solution start that way? | Θ₂ᴾ-complete |
| Two label tables and a budget | Does every reachable completion fit? | Π₂ᴾ-complete, even with optimal solutions supplied for both tables |
| A unary side and a binary budget | Does every reachable board fit? | In Π₂ᴾ and P with logarithmic advice. A classification as NP-hard under polynomial-time many-one reductions would imply P = NP |

**The last two rows have different inputs.** In row five, a completion chooses one of the two labels printed at each cell and uses each label once. Both given tables can be optimal at the budget while other completions require two extra moves. In row six, the input contains no tables. For each side the answer switches only once as the budget rises. A hypothetical polynomial-time many-one reduction from SAT to this threshold would let us prune candidates without asking the puzzle oracle.

For each puzzle we leave open whether a uniform deterministic algorithm can compute the exact maximum in time polynomial in the side length. If both numbers are binary, the board can be exponentially large in the input length. The upper bound is then the second universal level of single-exponential time, Π₂E. A single fixed side length such as five gives one finite maximum. We do not determine its numerical value.

For each game, a proof excluding every deterministic algorithm polynomial in the side length for the exact maximum would imply P ≠ NP. If P = NP, the polynomial hierarchy collapses to P and binary search recovers the maximum from the threshold test. The reverse implication is open. For a fixed side, discovering and justifying the answer is a different task from returning a known constant.

## How the results build on earlier work

The bounded-distance problem for sliding tiles has a classical NP-completeness proof. The [sliding paper](paper-grid/paper.pdf) builds an exact cost construction to study the stronger promises above. The [Loopover paper](paper-loop/paper.pdf) encodes the minimum number of vertex-disjoint paths covering a graph in the exact distance of a unit-shift puzzle. The [two-table paper](paper-uncertain/paper.pdf) uses only choices among triples of cells, with every completion solvable. The papers identify earlier bounds and what the constructions add. They share lemmas and are part of one project.

The [search paper](manuscript/paper.pdf) gives exponentially many distinct expansions with a two-move Manhattan error for the A\* and IDA\* rules it defines. Other papers treat richer heuristics, local search, counting and near-optimal routing. A lower bound for a specific solver does not settle the time needed by every algorithm.

For the [sliding approximation algorithm](paper-transport/paper.pdf), let M be the Manhattan sum, d the true minimum and L the constructed length. For every solvable input, M ≤ d ≤ L ≤ M + O(n²√n). The gap d − M measures the error in the estimate. The algorithm’s own excess is L − d. Its relative excess tends to zero on positions requiring order n³ moves. This guarantee does not improve the numerical upper bound for the 24-puzzle.

<a id="papers"></a>

## Papers

The first four papers cover complexity classifications. All 11 papers are available in both languages.

| # | Topic | English | Chinese | Verification |
|---|---|---|---|---|
| 1 | Worst distance with only a size and a budget | [English PDF](paper-size/paper.pdf) | [Chinese PDF](paper-size/paper-zh.pdf) | [Notes](paper-size/README.md) |
| 2 | Optimal moves in sliding tiles | [English PDF](paper-grid/paper.pdf) | [Chinese PDF](paper-grid/paper-zh.pdf) | [Notes](paper-grid/README.md) |
| 3 | Optimal moves in Loopover | [English PDF](paper-loop/paper.pdf) | [Chinese PDF](paper-loop/paper-zh.pdf) | [Notes](paper-loop/README.md) |
| 4 | Worst completions of two tables | [English PDF](paper-uncertain/paper.pdf) | [Chinese PDF](paper-uncertain/paper-zh.pdf) | [Notes](paper-uncertain/README.md) |
| 5 | Exponential search with a two-move error | [English PDF](manuscript/paper.pdf) | [Chinese PDF](manuscript/paper-zh.pdf) | [Notes](manuscript/README.md) |
| 6 | Pattern databases and price information | [English PDF](paper-pdb/paper.pdf) | [Chinese PDF](paper-pdb/paper-zh.pdf) | [Notes](paper-pdb/README.md) |
| 7 | Reaching the Manhattan bound | [English PDF](paper-excess/paper.pdf) | [Chinese PDF](paper-excess/paper-zh.pdf) | [Notes](paper-excess/README.md) |
| 8 | A majority of shortest solutions | [English PDF](paper-passage/paper.pdf) | [Chinese PDF](paper-passage/paper-zh.pdf) | [Notes](paper-passage/README.md) |
| 9 | Local minima and escape costs | [English PDF](paper-basin/paper.pdf) | [Chinese PDF](paper-basin/paper-zh.pdf) | [Notes](paper-basin/README.md) |
| 10 | Temperature and random search | [English PDF](paper-temperature/paper.pdf) | [Chinese PDF](paper-temperature/paper-zh.pdf) | [Notes](paper-temperature/README.md) |
| 11 | Routes with small additive error | [English PDF](paper-transport/paper.pdf) | [Chinese PDF](paper-transport/paper-zh.pdf) | [Notes](paper-transport/README.md) |

<a id="reproduce"></a>

## Reproducing the results

**11 studies, 22 paper PDFs.** All 1,966 Lean source files have successful build records. The two tables of axiom dependencies cover 18,911 explicit theorem declarations including intermediate steps. [Scope and limitations](DISCLAIMER.md#english) · [Main table](checks/theorems.tsv) · [Supplementary table](checks/supplements.tsv)

From the extracted root directory, use Python 3.11 or later with no third-party libraries for the first two commands. The first checks saved verification records and small examples. The second adds more checks. Neither one invokes Lean.

~~~sh
python -B -X utf8 check/quick.py
python -B -X utf8 check/quick.py --full
~~~

If you use elan, run `elan which lean` in the extracted root and pass that executable's absolute path with `--lean` to each Lean check below. The build runs in temporary directories outside the project. Use the same compiler there.

Use Lean 4.8.0 with its bundled Init library. The first command below checks the four-board example. The second rebuilds the main proof set in a fresh directory. For a local compiler add `--lean PATH`. The build needs no project cache or mathlib. Reduce the job count to limit memory use.

~~~sh
python -B -X utf8 check/lean_verify.py example
python -B -X utf8 check/lean_verify.py --jobs 5 --report rerun.json
~~~

For a full rebuild that also prints the axiom dependencies of all 18,716 explicit theorem declarations in the main set, use the following command in place of the last one. The [table](checks/theorems.tsv) gives the file, line, visibility, Lean name and axioms of each theorem, including internal lemmas and generated cases.

~~~sh
python -B -X utf8 check/theorems.py --jobs 5 --report all.json
~~~

[Proof index](PROOFS.md) · [Formal statements](STATEMENTS.md) · [Targets](check/targets.json) · [Verification report](复核记录.md) · [Checksums](MANIFEST.sha256)

Each paper includes a BUILD.md for the pinned official JMLR style and Tectonic. The original style file and fonts are external inputs.

## A closer check of the size-only argument

How much work goes into **constructing** the question? An explicit decision procedure checks all $2^v$ assignments of a circuit with $v$ input variables, then writes at most 71 symbols. The short output gives no guarantee that the conversion was fast. Conversely, if a correct polynomial-time conversion were available, the pruning procedure would produce a satisfying assignment whenever one exists, without asking for any God’s number. [The supplement](transfer-audit/README.md) records every call to the conversion procedure and adds the individual charges to the internal work.

The main audit above covers 1,940 modules and 18,716 explicit theorems. The command below checks [one more module](transfer-audit/TransferAudit.lean) containing 16 additional theorems. Its 55 dependencies have already been counted in the main audit.

~~~sh
python -B -X utf8 transfer-audit/verify.py --jobs 4
~~~

## Distance certificates

The [distance supplement](size-floor/README.md) proves the K + 1 test, a lower bound above n³ on the worst-case sliding distance for every side n ≥ 3, and a limitation of two-stage methods. If every solvable start must reach a fixed set of complete positions in at most r moves, a 24-puzzle set at r = 20 needs at least 70,418,441,877,266,164 distinct positions. A five-by-five Loopover set at r = 10 needs at least 13,110,813,825,076. These bounds count positions across all starts. A single argument could cover many of them simultaneously. We have not ruled out a formula or an efficient algorithm that uses only the side length.

~~~sh
python -B -X utf8 size-floor/counts.py
python -B -X utf8 size-floor/verify.py --jobs 4 --report distance.json
~~~

The first command checks the arithmetic with the Python standard library. The second checks 23 additional modules with 61 shared dependencies and compares 55 selected declarations.

## Routes from all starts

Choose a route separately for each solvable start. Record the position after 20 moves for the 24-puzzle or 10 for five-by-five Loopover, stopping at the goal if reached earlier. Even if the records are collected only afterwards, the same two lower bounds above hold. The [third supplement](exact-size/README.md) also gives a conditional test using short candidate lists. It adds two Lean files with 14 explicit theorems, including two private lemmas.

~~~sh
python -B -X utf8 exact-size/check.py
python -B -X utf8 exact-size/verify.py --jobs 4
python -B -X utf8 check/supplements.py --jobs 4
~~~

The last command rebuilds the three supplements together and compares all 195 supplementary theorem entries against the saved table. For a complete theorem-by-theorem rebuild, run both `check/theorems.py` and `check/supplements.py`. The examples, PDF checks and external dependencies have separate checks.

<a id="licenses"></a>

## Citation and licenses

Cite the relevant title, the revision or file checksum, the year and the source of the copy used. Original code, including Lean proofs, is covered by the [MIT license](LICENSE). The manuscript helpers retain their template licenses. Original text, illustrations, preprints and documentation are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit the work, link the license and identify changes. Cited works, fonts, styles and other third-party tools retain their own terms. The preprints carry no claim of submission, acceptance or endorsement.
