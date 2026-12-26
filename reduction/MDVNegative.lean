-- SPDX-License-Identifier: MIT
import MDVEnumerate
/-! 完整的局部必要条件。只需按每张初始牌的位移和枚举有限步。 -/
namespace MDVisit
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem tap_check : exhaustive tap (tapWords false ++ tapWords true)=true := by decide
theorem backup_check : exhaustive backup (backupWords false)=true := by decide
theorem clock_check : exhaustive clock [clockWord]=true := by decide
theorem cross_check : exhaustive cross crossWords=true := by decide

variable {cs : Word}

theorem split_mem {A : Type} {a : A} {l r : List A} (m : a∈l++r) : a∈l ∨ a∈r := by
  induction l with
  | nil => exact Or.inr m
  | cons x xs ih =>
    rcases List.mem_cons.mp m with eq|h
    · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
    exact (ih h).imp (List.mem_cons_of_mem _) id

theorem tap_only (v : Legal tap cs) : ∃ b, cs∈tapWords b := by
  have m := exhaustive_ok tap_well tap_check v
  rcases split_mem m with u|u
  · exact ⟨false,u⟩
  exact ⟨true,u⟩

theorem backup_only (v : Legal backup cs) : cs∈backupWords false :=
  exhaustive_ok backup_well backup_check v

theorem clock_only (v : Legal clock cs) : cs=clockWord := by
  simpa using exhaustive_ok clock_well clock_check v

theorem cross_only (v : Legal cross cs) : cs∈crossWords :=
  exhaustive_ok cross_well cross_check v

#print axioms tap_only
#print axioms cross_only

end MDVisit
