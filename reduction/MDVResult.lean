-- SPDX-License-Identifier: MIT
import MDVNegative
import MDVPositive

/-!
无外部上下文假定的局部等价。一次访问可以和其他门的完整访问交错，
投影回该门时按原顺序串联。串联后逐次更新同一张牌表，不能重置。
空格在核心内部时不得暂停，入口和出口之间的内部约束由 Visits 记录。
-/
namespace MDVisit
variable {cs : Word}

theorem tap_iff : Legal tap cs ↔ ∃ b, cs∈tapWords b := by
  refine ⟨tap_only,?_⟩
  rintro ⟨b,m⟩
  cases b with
  | false => exact covered_legal early_ok m
  | true => exact covered_legal late_ok m

theorem backup_iff : Legal backup cs ↔ cs∈backupWords false :=
  ⟨backup_only,covered_legal backup_ok⟩

theorem backup_paid (m : cs∈backupWords true) : Extra backup cs :=
  covered_paid escape_ok m

theorem clock_iff : Legal clock cs ↔ cs=clockWord := by
  refine ⟨clock_only,fun h => covered_legal clock_ok ?_⟩
  exact List.mem_cons.mpr (Or.inl h)

theorem cross_iff : Legal cross cs ↔ cs∈crossWords :=
  ⟨cross_only,covered_legal cross_ok⟩

theorem tap_cost (m : Mount) : amount (m.install tap).tiles=8 :=
  (m.mass _).trans (by decide)

theorem backup_cost (m : Mount) : amount (m.install backup).tiles=8 :=
  (m.mass _).trans (by decide)

theorem clock_cost (m : Mount) : amount (m.install clock).tiles=4 :=
  (m.mass _).trans (by decide)

theorem cross_cost (m : Mount) : amount (m.install cross).tiles=8 :=
  (m.mass _).trans (by decide)

#print axioms tap_iff
#print axioms backup_iff
#print axioms backup_paid
#print axioms clock_iff
#print axioms cross_iff
end MDVisit
