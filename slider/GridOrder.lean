-- SPDX-License-Identifier: MIT
import GridSlots

/-!
产生下游需要的固定普通块表、按位序的开关块表和改序证明。
只要求普通块成员集合一致，不要求各输入下生成的列表顺序一致。
-/
namespace Grid
open TileCharge Physical SwitchCost
variable {m n : Nat} {k : Kit}

def order : (m : Nat) → List (Fin m)
  | 0 => []
  | m+1 => 0 :: (order m).map Fin.succ

theorem order_mem (i : Fin m) : i ∈ order m := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [order]
    refine Fin.cases (by simp) (fun j => ?_) i
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,ih j,rfl⟩))

theorem order_once (f : Fin m → Cell) (inj : ∀ i j, f i = f j → i = j) :
    Unique ((order m).map f) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [order,List.map_cons,List.map_map]
    refine ⟨?_,ih _ (fun i j h => Fin.succ_inj.mp (inj i.succ j.succ h))⟩
    intro mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact Fin.succ_ne_zero i (inj i.succ 0 eq)

theorem filter_sub (ms : List Mark) (p : Mark → Bool) (t : Mark)
    (ht : t ∈ ms.filter p) : t ∈ ms := by
  induction ms with
  | nil => contradiction
  | cons y ms ih =>
    rw [List.filter] at ht
    split at ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · simp
      simp [ih ht]
    simp [ih ht]


theorem quiet_once (h : k.Ready n) : Unique (k.quiet.map Mark.lo) := by
  have all := head_uniqueness h.fresh
  change Unique ((k.special ++ k.plan.body).map Mark.lo) at all
  rw [List.map_append] at all
  have uniq := (peel _ _ all).2
  unfold Kit.quiet
  generalize k.plan.body = ms at uniq ⊢
  induction ms with
  | nil => trivial
  | cons x ms ih =>
    rw [List.filter]
    split
    · refine ⟨?_,ih uniq.2⟩
      intro hit
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hit
      exact uniq.1 (List.mem_map.mpr ⟨t,filter_sub _ _ _ ht,eq⟩)
    exact ih uniq.2

variable {w : Wires m} {z : Bits m} {ts : List Mark}

def Wires.ordered (w : Wires m) (z : Bits m) (k : Kit) (ts : List Mark) :=
  ts ++ (order m).map (w.live z k)

theorem Marked.permutes (slots : Marked k (w.tags z)) (h : k.Ready n)
    (once : Unique (ts.map Mark.lo)) (quiet : ∀ t, t ∈ ts ↔ t ∈ k.quiet) :
    Permutes k.plan (w.ordered z k ts) := by
  constructor
  · intro t
    rw [Wires.ordered,concat_member,quiet,slots.body_iff h]
    simp only [List.mem_map,order_mem,true_and]
  rw [Wires.ordered,List.map_append,List.map_map]
  refine unique_append _ _ once (order_once _ (slots.live_one h)) ?_
  intro x hx hit
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
  obtain ⟨old,fixed⟩ := (k.quiet_iff _).mp ((quiet _).mp ht)
  have e := same_lo h (slots.live_body h i) old eq
  rw [← e,slots.live_on h] at fixed
  contradiction

#print axioms quiet_once
#print axioms Marked.permutes

end Grid
