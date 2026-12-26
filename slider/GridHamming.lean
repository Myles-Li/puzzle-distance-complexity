-- SPDX-License-Identifier: MIT
import GridIndex

/-!
从实际装配表到汉明代价的等式。输入只指定双端交口编号及位序。
交口入选模式须由图层证明，此处不假设任何距离或计数。
-/
namespace Grid
open TileCharge Physical SwitchCost
variable {m n : Nat} {k : Kit} {w : Wires m} {z y : Bits m} {vs : List Nat}

namespace Marked

theorem pipe_mem (slots : Marked k (w.tags z)) (i : Fin m) : w.pipe i ∈ k.ids := by
  have mem := (slots.ends _ _ (w.tags_pipe z i)).1
  simp [Kit.ids,mem]

theorem slot_eq (slots : Marked k (w.tags z)) (i : Fin m) (f : Nat → Bool) :
    poll k f (w.pipe i) = (f (if z i then w.right i else w.left i)).toNat := by
  obtain ⟨u,at_u,want⟩ := slots.desired (w.tags_pipe z i)
  rw [poll,at_u]
  change (f u.Wanted).toNat = _
  rw [want]
  rfl

theorem no_slot (slots : Marked k (w.tags z)) (j : Nat)
    (off : ∀ i, w.pipe i ≠ j) (f : Nat → Bool) : poll k f j = 0 := by
  have zero : w.tags z j = none := by
    cases e : w.tags z j with
    | none => rfl
    | some t =>
      obtain ⟨i,hit,_⟩ := (w.tags_iff _ _ _).mp e
      exact False.elim (off _ hit)
  rw [poll,slots.code,signals,zero]
  rfl

theorem all_slots (slots : Marked k (w.tags z)) (d : Junction.distinct k.ids)
    (f : Nat → Bool) :
    sumOn (poll k f) k.ids =
      total m (fun i => (f (if z i then w.right i else w.left i)).toNat) := by
  let val := fun i => (f (if z i then w.right i else w.left i)).toNat
  let row := fun (j : Nat) (i : Fin m) => if w.pipe i = j then val i else 0
  have eq : ∀ j, poll k f j = total m (row j) := by
    intro j
    by_cases mem : ∃ i, w.pipe i = j
    · obtain ⟨i,rfl⟩ := mem
      have single : ∀ l, l ≠ i → row (w.pipe i) l = 0 := by
        intro l ne
        exact if_neg (fun hit => ne (w.one _ _ hit))
      rw [total_single _ i single,slots.slot_eq]
      simp [row,val]
    have off : ∀ i, w.pipe i ≠ j := fun i hit => mem ⟨i,hit⟩
    rw [slots.no_slot _ off,total_empty _ (fun i => if_neg (off i))]
  rw [sum_ext _ _ (fun j => total m (row j)) (fun j _ => eq j),sum_swap]
  exact congrArg (total m) (funext (fun i => sum_hit _ d _ (slots.pipe_mem i) (val i)))

end Marked

theorem Marked.active (slots : Marked k (w.tags z)) (h : k.Ready n) :
    flaggedCount k.plan.sw.active k.plan.body = m := by
  rw [h.active_eq,slots.all_slots h.frame.distinct]
  exact total_one m

theorem Marked.distance (slots : Marked k (w.tags z)) (h : k.Ready n)
    (code : w.Reads vs y) : k.plan.sw.distance vs k.plan.body = SwitchCost.distance z y := by
  rw [h.miss_eq,slots.all_slots h.frame.distinct]
  apply congrArg (total m)
  funext i
  cases e : z i <;> cases p : y i <;> simp [miss,(code i).1,(code i).2,e,p]

def rawCost (k : Kit) (i : Bool) (err : Nat) :=
  k.plan.base + 2*(k.plan.fixed + k.plan.depth + k.plan.tip i + err)

theorem Marked.cost (slots : Marked k (w.tags z)) (h : k.Ready n)
    (code : w.Reads vs y) (i : Bool) : k.plan.cost i vs = rawCost k i (SwitchCost.distance z y) := by
  rw [RootPlan.cost,slots.distance h code]
  rfl

#print axioms Marked.all_slots
#print axioms Marked.active
#print axioms Marked.distance
#print axioms Marked.cost

end Grid
