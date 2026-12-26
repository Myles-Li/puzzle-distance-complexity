# Research status and disclaimer · 研究说明与免责声明

[English](#english) · [中文](#中文) · [README](README.md) · [Proof map / 证明索引](PROOFS.md)

## English

**These are independent research preprints. They have not undergone external peer review.** AI systems contributed substantially to the mathematical exploration, drafting, translation, programming, formalization and internal checks. The papers share constructions and lemmas. Internal checks by multiple assistants do not constitute independent peer review. Use of the JMLR preprint style implies no affiliation or endorsement.

### What has been checked

Lean 4.8.0 accepted the proofs of the formal statements included in this release under the definitions, hypotheses and axioms recorded in the source. The [main table](checks/theorems.tsv) and [supplementary table](checks/supplements.tsv) list axiom dependencies for explicit theorem declarations, including private lemmas. The counts include auxiliary results and generated cases. For an explanation of the distinction between a checked proof and its intended meaning, see [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

A reader still needs to check that the definitions capture the intended rules, that the hypotheses hold in each application, and that each informal claim matches its formal statement. The papers also use pen-and-paper arguments for machine encodings, bit complexity, some probability estimates and results from the literature. The checks do not certify every executable program or measure its running time. [External verification notes](checks/external-pair-check-en.md) distinguish the successful separate replay of 56 project modules from a further attempt to replay all imported libraries from scratch, which timed out without a verdict.

### What remains open in this work

- We do not determine the exact five-by-five maximum for either puzzle. The 24-puzzle interval in the [research report](研究报告.md) is attributed to [public computational reports](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A087/A087725.seq). We did not rerun those computations. The coverage proofs use neither endpoint.
- The threshold with a unary side length, a binary budget and a fixed target belongs to Π₂ᴾ. We establish Π₂ᴾ-completeness for a different problem whose input also specifies two label tables. We do not establish unconditional completeness for the size-only threshold.
- The lower bounds on distinct intermediate positions count positions across all starts. They imply no general requirement to enumerate or store those positions. The search lower bounds assume the rules stated in the papers. We neither rule out nor give a uniform algorithm polynomial in the side length for the exact maximum. We do not settle P versus NP.

We welcome corrections, counterexamples and earlier references. Please identify the version, file and theorem or page, and give the smallest reproducible example when possible. Claims of contribution refer to the results developed here. Priority may require further literature review. See [the license information](README.md#licenses) for reuse terms.

## 中文

**本项目收录的是独立研究预印本，尚未经过外部同行评审。** 人工智能系统深度参与了数学探索、写作、翻译、程序开发、形式化证明和内部核查。各篇共用部分构造和引理。多名 AI 助手的内部复核不能代替独立同行评审。采用 JMLR 预印本样式仅为排版需要，不表示与该期刊有关联或获得其认可。

### Lean 核验了什么

本版收录的形式化证明均已通过 Lean 4.8.0 检查。检查以源码中的定义、前提和公理为准。[主体公理表](checks/theorems.tsv)和[补充公理表](checks/supplements.tsv)逐条列出显式定理声明的公理依赖，包括私有引理。数量中包含辅助引理和程序生成的分情况证明，不能当作独立成果的数量。关于“证明有效”和“命题是否表达本意”的区别，可查阅 [Lean 官方说明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)。

仍需人工核对游戏规则的形式化定义、各项假设在应用中是否满足，以及正文与形式化命题是否一致。论文中的通用机器编码、位运算时间换算、部分概率推导和引用的外部定理也需要单独审读。上述检查不保证每个可执行程序都符合预期，也不验证它的实际运行时间。[外部复核记录](checks/external-pair-check.md)区分了两次检查。外部项目的 56 个模块已单独重放通过，另一次从空环境重放全部导入库的尝试超时，未得结论。

### 哪些问题仍未解决

- 本项目没有确定 24p 或普通五阶 Loopover 的上帝之数。[研究报告](研究报告.md)所引 24p 数值区间来自[公开计算记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A087/A087725.seq)，本项目没有重做这两项大规模计算。覆盖下界不依赖其中任何一端。
- 固定目标，只给一元边长和二进制步数上限时，阈值判定属于 Π₂ᴾ。我们证明 Π₂ᴾ 完全性时，输入还包含两张编号表。只给边长和步数的版本没有得到无条件的完全性证明。
- 中间局面数下界统计所有起点合起来会出现多少种不同局面。它无法推出必须逐一枚举或存储这些局面。搜索下界也有各自的算法前提。对精确上帝之数，本项目既未给出关于边长的统一多项式时间算法，也未排除这类算法。P 与 NP 的关系仍未解决。

欢迎指出错误、反例或更早的文献。请尽量注明版本、文件、定理编号或页码，并附最小可复现的例子。文中对贡献的描述限于本项目给出的构造和证明，首创性仍有赖于进一步的文献核对。复用条款见[引用与许可](README.zh-CN.md#licenses)。
