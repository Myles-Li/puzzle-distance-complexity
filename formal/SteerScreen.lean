-- SPDX-License-Identifier: MIT
-- 把先前的并集界提升为一张实际的单矩形检验清单，允许对每条检验分别计条件失败数。
import SteerTail
import sparse.CrossFinal
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift
open SampleFlux (Cut Roster)
variable {n d k m a b j : Nat} {B : Nat → Board}

structure Watch where
  region : Cut
  bound : Nat
  lower : Bool

def Watch.ok (w : Watch) (x : Nat) :=
  if w.lower then w.bound≤x else x≤w.bound
def Watch.pass (w : Watch) (n : Nat) (X : Board) := w.ok (w.region.count n X)

noncomputable def loss (n : Nat) : List Watch → Board → Nat
  | [],_ => 0
  | w::L,X => indicator (¬w.pass n X)+loss n L X

def Screen (n d : Nat) (P : Board → Prop) (k : Nat) :=
  ∃ L : List Watch, L.length≤k ∧
    (∀ w∈L, ∀ m B, Roster (Regular n) m B → Reliable d m B (w.pass n) 1) ∧
    ∀ X, (∀ w∈L, w.pass n X) → P X

namespace Screen
variable {P Q : Board → Prop}

theorem single (w : Watch)
    (h : ∀ m B, Roster (Regular n) m B → Reliable d m B (w.pass n) 1) :
    Screen n d (w.pass n) 1 := by
  refine ⟨[w],Nat.le_refl _,?_,fun _ u => u w (by simp)⟩
  intro v hv
  simp at hv
  exact hv.symm ▸ h

theorem low (q : Cut) (h : ∀ m B, Roster (Regular n) m B →
    Reliable d m B (fun X => a≤q.count n X) 1) :
    Screen n d (fun X => a≤q.count n X) 1 :=
  single ⟨q,a,true⟩ h

theorem high (q : Cut) (h : ∀ m B, Roster (Regular n) m B →
    Reliable d m B (fun X => q.count n X≤a) 1) :
    Screen n d (fun X => q.count n X≤a) 1 :=
  single ⟨q,a,false⟩ h

theorem raise (e : Screen n d P a) (h : a≤b) : Screen n d P b := by
  obtain ⟨L,len,w,g⟩ := e
  exact ⟨L,Nat.le_trans len h,w,g⟩

theorem mono (e : Screen n d P a) (h : ∀ X, P X → Q X) : Screen n d Q a := by
  obtain ⟨L,len,w,g⟩ := e
  exact ⟨L,len,w,fun X u => h X (g X u)⟩

theorem join {α : Type} {L J : List α} {v : α} : v∈L++J ↔ v∈L ∨ v∈J := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.cons_append,List.mem_cons,ih]
    exact or_assoc.symm

theorem pair (e : Screen n d P a) (h : Screen n d Q b) :
    Screen n d (fun X => P X ∧ Q X) (a+b) := by
  obtain ⟨L,len,w,g⟩ := e
  obtain ⟨J,ml,v,u⟩ := h
  refine ⟨L++J,by rw [List.length_append];omega,?_,?_⟩
  · intro t ht
    exact (join.mp ht).elim (w _) (v _)
  intro X f
  exact ⟨g X (fun t ht => f t (join.mpr (.inl ht))),
    u X (fun t ht => f t (join.mpr (.inr ht)))⟩

theorem range (k : Nat) (P : Nat → Board → Prop)
    (h : ∀ i, i<k → Screen n d (P i) a) :
    Screen n d (fun X => ∀ i, i<k → P i X) (k*a) := by
  induction k with
  | zero =>
    exact ⟨[],Nat.zero_le _,fun _ w => False.elim (by simp at w),
      fun _ _ _ v => False.elim (by omega)⟩
  | succ k ih =>
    rw [Nat.succ_mul]
    refine ((ih (fun i hi => h i (by omega))).pair (h k (by omega))).mono ?_
    rintro X ⟨p,q⟩ i u
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with t|rfl
    · exact p i t
    exact q

theorem expense (L : List Watch)
    (h : ∀ w∈L, Reliable d m B (w.pass n) 1) :
    2^d*total m (fun i => loss n L (B i))≤m*L.length := by
  induction L with
  | nil => simp [loss,zero_total]
  | cons w L ih =>
    have a := h w (by simp)
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold Reliable at a
    simp only [loss,total_add,Nat.mul_add,Nat.mul_succ,List.length_cons,Nat.mul_one] at *
    omega

theorem clear {X : Board} {L : List Watch} (h : loss n L X=0) :
    ∀ w∈L, w.pass n X := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [loss] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|p
    · apply Classical.byContradiction
      intro bad
      rw [yes bad] at h;omega
    exact ih (by omega) _ p

end Screen

#print axioms Screen.expense
#print axioms Screen.clear
end Ticket

