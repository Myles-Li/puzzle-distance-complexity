-- SPDX-License-Identifier: MIT
import GridWeight
import SwitchCost

/-!
把外部位序对应到管号。数目用 SwitchCost.total 计算，
故与另一条证明中的位串距离逐字同一，允许管表次序任意。
-/
namespace Grid
open SwitchCost
variable {m n : Nat}

theorem sum_ext (js : List Nat) (f g : Nat → Nat)
    (h : ∀ j, j ∈ js → f j = g j) : sumOn f js = sumOn g js := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [sumOn,sumOn,h _ (by simp),ih (fun _ hj => h _ (by simp [hj]))]

theorem sum_off (js : List Nat) (f : Nat → Nat) (h : ∀ j, j ∈ js → f j = 0) :
    sumOn f js = 0 := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [sumOn,h _ (by simp),ih (fun _ hj => h _ (by simp [hj])),Nat.zero_add]

theorem sum_hit (js : List Nat) (d : Junction.distinct js) (x : Nat) (mem : x ∈ js)
    (v : Nat) : sumOn (fun j => if x = j then v else 0) js = v := by
  induction js with
  | nil => contradiction
  | cons i js ih =>
    rw [sumOn]
    by_cases e : x = i
    · rw [if_pos e,sum_off js _ (fun j hj => if_neg (by
        intro bad
        exact d.1 ((bad.symm.trans e) ▸ hj))), Nat.add_zero]
    rw [if_neg e,ih d.2 ((List.mem_cons.mp mem).resolve_left e),Nat.zero_add]

theorem sum_swap (js : List Nat) (f : Nat → Fin m → Nat) :
    sumOn (fun j => total m (f j)) js = total m (fun i => sumOn (fun j => f j i) js) := by
  induction js with
  | nil => exact (total_zero _).symm
  | cons j js ih =>
    simp only [sumOn]
    rw [ih,total_add]

theorem total_empty (f : Fin m → Nat) (h : ∀ i, f i = 0) : total m f = 0 := by
  rw [show f = fun _ => 0 from funext h,total_zero]

theorem total_single (f : Fin m → Nat) (i : Fin m) (h : ∀ j, j ≠ i → f j = 0) :
    total m f = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i h
    · intro h
      rw [total,total_empty _ (fun j => h j.succ (Fin.succ_ne_zero j)),Nat.add_zero]
    intro h
    rw [total,h _ (Ne.symm (Fin.succ_ne_zero _)),Nat.zero_add]
    exact ih _ j (fun l ne => h l.succ (fun eq => ne (Fin.succ_inj.mp eq)))


structure Wires (m : Nat) where
  pipe : Fin m → Nat
  left : Fin m → Nat
  right : Fin m → Nat
  one : ∀ i j, pipe i = pipe j → i = j

namespace Wires

def locate (j : Nat) : (m : Nat) → (Fin m → Nat) → Option (Fin m)
  | 0, _ => none
  | m+1, f => if f 0 = j then some 0
    else (locate j m (fun i => f i.succ)).map Fin.succ

theorem located (j : Nat) (f : Fin m → Nat) (i : Fin m) (hit : locate j m f = some i) :
    f i = j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [locate] at hit
    split at hit
    · next yes =>
      have eq := Option.some.inj hit
      exact eq ▸ yes
    cases e : locate j m (fun i => f i.succ) with
    | none => rw [e] at hit; contradiction
    | some k =>
      rw [e] at hit
      have eq : k.succ = i := Option.some.inj hit
      rw [← eq]
      exact ih _ _ e

theorem absent (j : Nat) (f : Fin m → Nat) (h : locate j m f = none) : ∀ i, f i ≠ j := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    rw [locate] at h
    split at h
    · contradiction
    next ne =>
      intro i
      refine Fin.cases ne (fun k => ?_) i
      cases e : locate j m (fun i => f i.succ) with
      | none => exact ih _ e k
      | some => rw [e] at h; contradiction

variable (w : Wires m)

def select (z : Bits m) (i : Fin m) : Tag := ⟨w.left i,w.right i,z i⟩
def tags (z : Bits m) (j : Nat) := (locate j m w.pipe).map (w.select z)

theorem tags_pipe (z : Bits m) (i : Fin m) : w.tags z (w.pipe i) = some (w.select z i) := by
  rw [tags]
  cases e : locate (w.pipe i) m w.pipe with
  | none => exact False.elim (absent _ _ e i rfl)
  | some k =>
    rw [w.one _ _ (located _ _ _ e)]
    rfl

theorem tags_iff (z : Bits m) (j : Nat) (t : Tag) :
    w.tags z j = some t ↔ ∃ i, w.pipe i = j ∧ w.select z i = t := by
  constructor
  · intro h
    rw [tags] at h
    cases e : locate j m w.pipe with
    | none => rw [e] at h; contradiction
    | some i =>
      rw [e] at h
      exact ⟨i,located _ _ _ e,Option.some.inj h⟩
  rintro ⟨i,rfl,rfl⟩
  exact w.tags_pipe z i

-- 错配读出的位由两个交口中恰有一个入树给出。
def Reads (vs : List Nat) (y : Bits m) :=
  ∀ i, (w.left i ∈ vs ↔ y i = false) ∧ (w.right i ∈ vs ↔ y i = true)

end Wires
#print axioms Wires.tags_iff
#print axioms sum_swap
#print axioms total_single

end Grid
