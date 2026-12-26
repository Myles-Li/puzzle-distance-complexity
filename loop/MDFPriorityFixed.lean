-- SPDX-License-Identifier: MIT
-- 两层选取按自下而上的依赖顺序定义，每个变量模式恰有一种服从附加时序门的扩展。
import MDFPriorityElect
namespace MDFlow.Priority
open Port DirectedTRVB
variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]

def assigned (v : V → Bool) : Gate V C → Bool
  | .inl x => v x
  | .inr (c,false) => elect S v (c,false) false
  | .inr (c,true) => elect S v (c,true) (elect S v (c,false) false)

theorem assigned_vars (v : V → Bool) : vars (assigned S v)=v := rfl

theorem assigned_forced (v : V → Bool) : Forced S (assigned S v) := by
  apply (elect_ok _ _).mpr
  rintro ⟨c,b⟩
  cases b <;> rfl

theorem fixed {ρ : Gate V C → Bool} (h : Forced S ρ) :
    ρ=assigned S (vars ρ) := by
  have k := (elect_ok _ _).mp h
  have a (c : C) : pick ρ (c,false)=elect S (vars ρ) (c,false) false := k _
  funext t
  rcases t with x|⟨c,b⟩
  · rfl
  · cases b with
    | false => exact a c
    | true =>
      have u := k (c,true)
      change pick ρ (c,true)=elect S (vars ρ) (c,true) (pick ρ (c,false)) at u
      rw [a c] at u
      exact u

#print axioms assigned_forced
#print axioms fixed
end MDFlow.Priority
