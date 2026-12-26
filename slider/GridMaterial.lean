-- SPDX-License-Identifier: MIT
import GridOffer

/-!
制表可以直接使用工厂原有的方块顺序。保留所有四块特殊头在其所属管，
只用全表长度计费。一次印刷无需重排，也无需对每个微块另查其管号。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost Upper.Forge
variable {n m j : Nat} {k : Kit} {w : Wires m} {β : Pos n}

theorem lookup_congr {xs ys : List Mark} (a : Unique (coverList xs)) (b : Unique (coverList ys))
    (same : ∀ t, t ∈ xs ↔ t ∈ ys) (x : Cell) : lookup x xs = lookup x ys := by
  cases h : lookup x xs with
  | some t =>
    have e := lookup_member h
    exact (lookup_hit b ((same _).mp e.1) e.2).symm
  | none =>
    cases g : lookup x ys with
    | some t =>
      have e := lookup_member g
      exact h.symm.trans (lookup_hit a ((same _).mpr e.1) e.2)
    | none => rfl

namespace Kit.Ready

theorem draw_all (h : k.Ready n) (β : Pos n) : board β k.all = k.raw.paint β := by
  funext x
  change Upper.index β (readCell k.all _) = Upper.index β (readCell k.raw.marks _)
  unfold readCell
  rw [lookup_congr h.fresh h.all_unique h.marks]

theorem length_all (h : k.Ready n) : k.plan.marks.length = k.all.length := by
  have len (ts : List Mark) : flaggedCount (fun _ => true) ts = ts.length := by
    induction ts with
    | nil => rfl
    | cons _ _ ih => simp [flaggedCount,ih,Nat.add_comm]
  rw [← len,← len]
  exact flags_reorder _ _ _ h.fresh h.all_unique h.marks

theorem count_all (h : k.Ready n) (home : emb β = corner0) :
    4*k.all.length ≤ n*n := by
  rw [← h.length_all]
  exact area (h.static home)

theorem used_all (h : k.Ready n) : k.ids.length ≤ k.all.length := by
  have few (js : List Nat) (hs : ∀ j, j ∈ js → j ∈ k.ids) :
      js.length ≤ (collectMarks k.bank js).length := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      obtain ⟨t,ht⟩ := h.inhabited j (hs j (by simp))
      have mem : t ∈ boxes (k.bank j) := (boxes_spec _ _).mpr ht
      have nonzero : 0 < (boxes (k.bank j)).length := by
        cases e : boxes (k.bank j) with
        | nil => rw [e] at mem; contradiction
        | cons => exact Nat.succ_pos _
      have small := ih (fun i hi => hs _ (by simp [hi]))
      rw [collectMarks,List.length_cons,List.length_append]
      omega
  exact few _ (fun _ t => t)

end Kit.Ready

def basic (k : Kit) (c : Nat) := 6*c + 2*(k.plan.fixed+k.plan.depth+1900*k.plan.scale)

theorem Family.no_sort (a : Family w k n) (z : Bits m) :
    basic k (a.kit z).all.length = a.K := by
  rw [← (a.ready z).length_all,← (a.perm z).size (a.ready z).fresh]
  have width : (a.root z).M = k.plan.M := rfl
  have hubs : (a.root z).t = k.plan.t := rfl
  rw [← a.cost z, startCost,RootPlan.base,basic]
  simp only [RootPlan.fixed,RootPlan.depth,RootPlan.scale,RootPlan.rate,
    RootPlan.D,width,hubs]
  rfl

#print axioms Kit.Ready.draw_all
#print axioms Kit.Ready.length_all
#print axioms Kit.Ready.used_all
#print axioms Family.no_sort


namespace StaticPrint
open Upper Upper.Pipe Upper.Units
variable {x : Cell}

theorem zero_total {xs : Net} (zero : total Unit.dots xs = 0) : Unit.dot x ∉ xs := by
  induction xs with
  | nil => exact List.not_mem_nil _
  | cons a xs ih =>
    rw [Units.total] at zero
    intro mem
    rcases List.mem_cons.mp mem with eq | later
    · subst a
      exact Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq zero))
    exact ih (Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq zero))) later

theorem fixedRod (t : Rod k j) : Unit.dot x ∉ t.sets none := by
  cases t with
  | empty => exact List.not_mem_nil _
  | ordinary => exact net_no_dot
  | marked u _ body =>
    apply zero_total
    exact (body.cost u.z).trans (by simp [Upper.Diagonal.price])

theorem solid (a : Factory k) (j : Nat) : Unit.dot x ∉ a.bank none j := by
  unfold Factory.bank
  split
  · exact net_no_dot
  split
  · exact fun hit => Bool.false_ne_true ((a.head false).dots hit).1
  split
  · exact fun hit => Bool.false_ne_true ((a.head true).dots hit).1
  split
  · exact fixedRod _
  exact List.not_mem_nil _

theorem box_length (xs : Net) (clean : ∀ x, Unit.dot x ∉ xs) :
    (boxes xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    cases u with
    | dot x => exact False.elim (clean x (by simp))
    | box m =>
      exact congrArg Nat.succ (ih (fun x mem => clean x (List.mem_cons_of_mem _ mem)))

#print axioms solid
#print axioms box_length
end StaticPrint

end Grid
