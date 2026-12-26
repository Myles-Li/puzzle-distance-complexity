# 数字华容道距离上界的外部证明复核

## 结论与适用范围

2026 年 12 月 26 日，本机复编、类型审计及逐模块重放通过。核验对象为 ciphrae 的 [nested_star_routing 固定提交](https://github.com/ciphrae/nested_star_routing/commit/a3406e3de2963cd44cfed29d341bb31d5d946e8a) 中的 [`SlidingPuzzle.NestedRouting.Central.pair_bound`](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean#L372-L384)。当边长 $n\ge256$ 时，对数字华容道中任意两个相互可达的局面 $B,T$，存在从 $B$ 到 $T$ 的合法移动序列，其步数至多为

$$
 n^3+4161n^2\ln n-12148n^2.
$$

[局面与单步移动](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Board/Basic.lean)使用格到编号的双射，编号零代表空格。每步交换空格与曼哈顿距离为一的邻格。[路径](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Board/Paths.lean)按单步计长。取 $T$ 为按行排好数字、空格在右下角的目标局面，即得正文需要的固定目标上界。这条外部定理只给存在性上界。最短距离不大于它，固定目标分量内的最大距离也不大于它。

原始声明从 [第 372 行](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean#L372-L384) 开始，第 384 行结束。第 347 至 363 行属于前一条对数估计。公式中的 `Real.log` 是自然对数。使用范围不包括 $n<256$、其他移动规则或互不可达的局面。

## 来源与隔离

- [工具链文件](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/lean-toolchain)锁定 [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1)，实际编译器提交为 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。从官方发布页取得 Linux x86-64 发行包，字节数 570405234，SHA-256 与 [GitHub 发布记录](https://api.github.com/repos/leanprover/lean4/releases/tags/v4.33.1)一致，为 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`。
- [项目配置](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/lakefile.toml)指定 mathlib v4.33.1。[锁定清单](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/lake-manifest.json)所列 9 个包均检出到指定 Git 提交，逐一检查 `HEAD` 和已跟踪文件。其中 [mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) 提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。
- 通过 GitHub 提交记录和目录树，逐个比对源码存档中的 100 个文件及含根在内的 21 棵树。根树对象为 `3347f9fc9e53daeb187c899fca83b4f3884d874b`。`NestedRouting/Final.lean` 的 SHA-256 为 `d0ef4ddffb27492c64a93e778db6fe72790a8db77f21eb7ad303bfc87acdaba8`。
- 在 WSL Ubuntu 的独立临时目录，用无特权用户、临时主目录、临时缓存和局部工具链执行，未安装全局工具。检查了项目配置、证明源、审计文件与构建脚本。没有运行上游 shell 脚本、比较器或研究代码。
- 为 37 个直接导入的 mathlib 模块请求[官方缓存](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/SECURITY.md)，限定 `mathlib4-master`，含传递依赖共 2396 个缓存单元。该次本机复编覆盖目标依赖的外部项目源码。mathlib 及配套库使用官方缓存，不计入从源码复编的 56 个模块。

## 从源码复编与读回

按 [`NestedRouting.Final`](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/NestedRouting/Final.lean) 的导入关系深度优先遍历，先编译依赖模块，再编译导入它们的模块。项目侧共有 56 份 Lean 源文件，包括 `MathlibRoots.lean`。从没有任何项目 `.olean` 的新目录开始，逐份以 `lean -t0 -j1 --root=. -o 输出文件 源文件` 生成模块，输出目录与缓存目录分开。搜索路径仅含此新目录、锁定的包构建目录及工具链本身。最后用同一工具链和参数检查未改动的 [`Checks/AuditNested.lean`](https://github.com/ciphrae/nested_star_routing/blob/a3406e3de2963cd44cfed29d341bb31d5d946e8a/Checks/AuditNested.lean)。

审计文件除了读出目标类型和依赖公理，还给出了一个完整的显式类型，由 `pair_bound` 直接填入。复编所得声明与该类型吻合，目标的依赖公理仅有 `propext`、`Classical.choice`、`Quot.sound`。

## 内核重放

另用发行包自带的 [`leanchecker`](https://github.com/leanprover/lean4/blob/v4.33.1/src/LeanChecker.lean) 重放。先单独核查 `NestedRouting.Final`，再对 `MathlibRoots` 和 `NestedRouting` 的全部编译模块逐个核查，每个模块在其对应导入环境中重放。两次返回码均为零，第二次列出的模块集合与 56 份已编译源码逐一对应。

额外尝试用 `leanchecker --fresh -v NestedRouting.Final` 从空环境重放包括导入库在内的声明。为控制对并行核验的影响，我把这项附加检查限为单核低优先级，并在运行 660 秒后停止。它没有给出判定，因此不计入通过项目。这个限制只用于本次附加尝试。

重放仍使用同版 Lean 内核。按[实现](https://github.com/leanprover/lean4/blob/v4.33.1/src/Lean/Replay.lean#L176-L185)，它跳过 `unsafe` 和 `partial` 常量。没有使用第二种独立内核。

[核验数据](external-pair-evidence.json)记录了工具链和依赖版本、直接导入的 mathlib 模块、56 份复编源码及 4 份配置与审计文件的 SHA-256、实际打印的类型与公理。按相对路径升序串接 56 份源码的原始字节，合计 765665 字节，SHA-256 为 `8e2ca99404af902c2d2f661416e96fdc9be71b2b871d4e24e7b3dd5235cc47b8`。

## 最小独立复核步骤

在独立环境准备 Lean 4.33.1、Git 和 Python 3。取上述指定提交和锁定依赖，在全新检出的 Git 仓库根目录检查配置，随后用 Bash 执行以下等效步骤。这里的 `lake env` 只用来提供依赖查找路径，项目自身的构建产物全部写入新的私有目录。

~~~bash
set -euo pipefail
test "$(git rev-parse HEAD)" = "a3406e3de2963cd44cfed29d341bb31d5d946e8a"
lean --version
mapfile -t imports < <(grep -hR -E '^import Mathlib\.' MathlibRoots.lean NestedRouting | cut -d' ' -f2 | sort -u)
test "${#imports[@]}" -eq 37
lake --no-cache exe cache get --repo=leanprover-community/mathlib4 --cache-from=master "${imports[@]}"
lake --no-cache env python3 - <<'PY'
import os, re, subprocess, tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as tmp:
    os.environ["LEAN_PATH"] = tmp + os.pathsep + os.environ["LEAN_PATH"]
    seen = set()
    def visit(module):
        if module in seen or module == "Std" or module.startswith("Mathlib."):
            return
        assert module == "MathlibRoots" or module.startswith("NestedRouting.")
        seen.add(module)
        path = Path(module.replace(".", "/") + ".lean")
        for child in re.findall(r"^import ([A-Za-z0-9_.]+)", path.read_text(), re.M):
            visit(child)
        dest = (Path(tmp) / path).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-t0", "-j1", "--root=.", "-o", dest, path], check=True)
    visit("NestedRouting.Final")
    assert len(seen) == 56
    subprocess.run(["lean", "-t0", "-j1", "--root=.", "Checks/AuditNested.lean"], check=True)
    os.environ["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["leanchecker", "-v", "NestedRouting.Final"], check=True)
    subprocess.run(["leanchecker", "-v", "MathlibRoots", "NestedRouting"], check=True)
PY
~~~

本记录对应独立外部工程。原工作区中 Lean 4.8.0 的 `Init` 工程没有导入这些新版 `.olean` 文件，两个工程之间的阈值应用依照上述模型对应和正文推导。
