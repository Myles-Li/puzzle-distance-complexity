/-
SPDX-License-Identifier: MIT
对每一数字块追踪一整个阶段。相遇前两槽按各自的速度走，
相遇后交换速度。每次交换的水平位移一格，竖向一格，总共两步。
-/
import GeoSlots
namespace Geo
open Classical
set_option maxHeartbeats 1300000
variable {q k : Nat} {X Y b e z : Int}

theorem stage_next (X Y b : Int) (p : Perm q) (k : Nat) :
    stage X Y b p (k+1)=compose (stage X Y b p k) (exchange X Y (marks q p b k)) := rfl

theorem plain_next (X Y : Int) (k : Nat) :
    plain X Y (k+1)=compose (plain X Y k) (exchange X Y (fun _ => False)) := rfl

theorem x_trace (ne : X≠Y) (b : Int) (p : Perm q) (i : Fin q) (be : bit e) (k : Nat) :
    stage X Y b p k (X,slot (originX b q) i e) =
      if k≤tick p i then
        (⟨(X,slot (originX b q) i e-2*(k:Int)),2*k⟩:Token)
      else ⟨(Y,slot b (p.to i) e),2*(tick p i+1)⟩ := by
  induction k with
  | zero => simp [stage,passes,unit]
  | succ k ih =>
    rw [stage_next,compose,ih]
    by_cases t : k≤tick p i
    · rw [if_pos t]
      by_cases eq : k=tick p i
      · have hit := (x_hits p b k i be).mpr eq
        unfold onX at hit
        rw [if_neg (by omega : ¬ k+1≤tick p i)]
        simp only [exch_x,if_pos hit,Token.mk.injEq,Prod.mk.injEq]
        have := align p b i e
        exact ⟨⟨trivial,by omega⟩,by omega⟩
      · have miss := mt (x_hits p b k i be).mp eq
        unfold onX at miss
        rw [if_pos (by omega : k+1≤tick p i)]
        simp only [exch_x,if_neg miss,Token.mk.injEq,Prod.mk.injEq]
        exact ⟨⟨trivial,by omega⟩,by omega⟩
    · have miss := mt (y_hits p b k i be).mp (by omega)
      unfold onY at miss
      rw [if_neg t,if_neg (by omega : ¬ k+1≤tick p i)]
      simp only [exch_y ne,if_neg miss,Nat.add_zero]

theorem y_trace (ne : X≠Y) (b : Int) (p : Perm q) (i : Fin q) (be : bit e) (k : Nat) :
    stage X Y b p k (Y,slot b (p.to i) e) =
      if k≤tick p i then (⟨(Y,slot b (p.to i) e),0⟩:Token)
      else ⟨(X,slot (originX b q) i e-2*(k:Int)),2*(k-tick p i)⟩ := by
  induction k with
  | zero => simp [stage,passes,unit]
  | succ k ih =>
    rw [stage_next,compose,ih]
    by_cases t : k≤tick p i
    · rw [if_pos t]
      by_cases eq : k=tick p i
      · have hit := (y_hits p b k i be).mpr eq
        unfold onY at hit
        rw [if_neg (by omega : ¬ k+1≤tick p i)]
        simp only [exch_y ne,if_pos hit,Token.mk.injEq,Prod.mk.injEq]
        have := align p b i e
        exact ⟨⟨trivial,by omega⟩,by omega⟩
      · have miss := mt (y_hits p b k i be).mp eq
        unfold onY at miss
        rw [if_pos (by omega : k+1≤tick p i)]
        simp only [exch_y ne,if_neg miss,Nat.add_zero]
    · have miss := mt (x_hits p b k i be).mp (by omega)
      unfold onX at miss
      rw [if_neg t,if_neg (by omega : ¬ k+1≤tick p i)]
      simp only [exch_x,if_neg miss,Token.mk.injEq,Prod.mk.injEq]
      exact ⟨⟨trivial,by omega⟩,by omega⟩



theorem x_slot (ne : X≠Y) (b : Int) (p : Perm q) (i : Fin q) (be : bit e) :
    stage X Y b p (4*q) (X,slot (originX b q) i e) =
      ⟨(Y,slot b (p.to i) e),2*(tick p i+1)⟩ := by
  have := tick_bound p i
  rw [x_trace ne b p i be,if_neg (by omega)]

theorem y_slot (ne : X≠Y) (b : Int) (p : Perm q) (i : Fin q) (be : bit e) :
    stage X Y b p (4*q) (Y,slot b (p.to i) e) =
      ⟨(X,slot (originX b q-8*(q:Int)) i e),2*(4*q-tick p i)⟩ := by
  have := tick_bound p i
  rw [y_trace ne b p i be,if_neg (by omega)]
  congr 2
  unfold slot
  omega

theorem x_free (X Y : Int) (p : Perm q) (free : ¬marked q (originX b q) z) (k : Nat) :
    stage X Y b p k (X,z) = ⟨(X,z-2*(k:Int)),2*k⟩ := by
  induction k with
  | zero => simp [stage,passes,unit]
  | succ k ih =>
    have miss := x_misses p k free
    unfold onX at miss
    rw [stage_next,compose,ih]
    simp only [exch_x,if_neg miss,Token.mk.injEq,Prod.mk.injEq]
    exact ⟨⟨trivial,by omega⟩,by omega⟩


theorem y_free (ne : X≠Y) (p : Perm q) (free : ¬marked q b z) (k : Nat) :
    stage X Y b p k (Y,z) = ⟨(Y,z),0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have miss := y_misses p k free
    unfold onY at miss
    rw [stage_next,compose,ih]
    simp only [exch_y ne,if_neg miss,Nat.add_zero]

theorem stage_off (nx : e≠X) (ny : e≠Y) (b : Int) (p : Perm q) (k : Nat) (z : Int) :
    stage X Y b p k (e,z) = ⟨(e,z),0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stage_next,compose,ih]
    simp only [exch_other nx ny,Nat.add_zero]

theorem plain_x (X Y z : Int) (k : Nat) :
    plain X Y k (X,z) = ⟨(X,z-2*(k:Int)),2*k⟩ := by
  induction k with
  | zero => simp [plain,passes,unit]
  | succ k ih =>
    rw [plain_next,compose,ih]
    simp [exch_x,Token.mk.injEq,Prod.mk.injEq]
    omega

theorem plain_off (nx : e≠X) (Y : Int) (k : Nat) (z : Int) :
    plain X Y k (e,z) = ⟨(e,z),0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [plain_next,compose,ih]
    simp [exchange,nx]

#print axioms x_slot
#print axioms y_slot
end Geo
