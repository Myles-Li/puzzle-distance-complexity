-- SPDX-License-Identifier: MIT
-- 对原三元公式独立枚举每个变量赋值。计数不通过图或棋盘定义。
import MDFExact
namespace MDFlow.Bip.Source
open DirectedTRVB
variable {I J : Type} (F : Triple I J)

def check (f : I → Bool) : Bool :=
  F.clauses.seq.all (fun j => places.seq.any (fun p => decide (f (F.lit j p).1=(F.lit j p).2)))

theorem check_iff (f : I → Bool) : check F f=true ↔ Satisfies F f := by
  simp [check,List.all_eq_true,List.any_eq_true,F.clauses.every,places.every,Satisfies]

variable [DecidableEq I]

def satCount := ((allBits F.atoms).seq.filter (check F)).length

theorem sat_card : Card (Satisfies F) (satCount F) := by
  refine ⟨_,apart_keep (allBits F.atoms).clean (check F),?_,rfl⟩
  intro f
  simp [List.mem_filter,(allBits F.atoms).every,check_iff]

variable [DecidableEq J]

theorem bit_value :
    satCount F=(number (graph F) / (2^((2*n F+1)*n F))) % (2^(2*n F+1)) := by
  have h := (sat_card F).unique (count F)
  rw [h,Nat.pow_mul]
  rfl

#print axioms sat_card
#print axioms bit_value
end MDFlow.Bip.Source
