/-
SPDX-License-Identifier: MIT
单个时刻的交换判据。给定活动槽 i 与静止槽 j=p(i)，两槽仅在
t=2(q+i−j) 相遇，且槽内两格不会与另一对槽混淆。
-/
import GeoInner
namespace Geo
set_option maxHeartbeats 1200000
open Classical
variable {q : Nat} {X Y b e z : Int} {t : Nat}

def bit (e : Int) := e=0 ∨ e=1
def slot (b : Int) (i : Fin q) (e : Int) := b+4*(i.val:Int)+e
def marked (q : Nat) (b z : Int) := ∃ i : Fin q, ∃ e, bit e ∧ z=slot b i e
def originX (b : Int) (q : Nat) := b+4*(q:Int)+1
def tick (p : Perm q) (i : Fin q) := 2*(q+i.val-(p.to i).val)

theorem tick_eq (p : Perm q) (i : Fin q) :
    (tick p i : Int)=2*(q:Int)+2*((i.val:Int)-((p.to i).val:Int)) := by
  have := (p.to i).isLt
  unfold tick
  omega

theorem tick_bound (p : Perm q) (i : Fin q) : 2≤tick p i ∧ tick p i+2≤4*q := by
  have := (p.to i).isLt
  have := i.isLt
  unfold tick
  omega

theorem align (p : Perm q) (b : Int) (i : Fin q) (e : Int) :
    slot (originX b q) i e = slot b (p.to i) e + 2*(tick p i:Int)+1 := by
  have h := tick_eq p i
  unfold slot originX
  omega

def onX (P : Int → Prop) (z : Int) := P (z-1) ∨ P (z-2)
def onY (P : Int → Prop) (z : Int) := P z ∨ P (z-1)

theorem x_hits (p : Perm q) (b : Int) (t : Nat) (i : Fin q) (be : bit e) :
    onX (marks q p b t) (slot (originX b q) i e-2*(t:Int)) ↔ t=tick p i := by
  constructor
  · rintro (⟨j,tm,col⟩|⟨j,tm,col⟩)
    · unfold bit at be
      unfold slot originX at col
      have eq : i=j := Fin.ext (by omega)
      subst j
      have := tick_eq p i
      omega
    · unfold bit at be
      unfold slot originX at col
      have eq : i=j := Fin.ext (by omega)
      subst j
      have := tick_eq p i
      omega
  · rintro rfl
    have h := tick_eq p i
    rcases be with rfl|rfl
    · exact Or.inl ⟨i,h,by unfold slot originX; omega⟩
    · exact Or.inr ⟨i,h,by unfold slot originX; omega⟩


theorem y_hits (p : Perm q) (b : Int) (t : Nat) (i : Fin q) (be : bit e) :
    onY (marks q p b t) (slot b (p.to i) e) ↔ t=tick p i := by
  constructor
  · rintro (⟨j,tm,col⟩|⟨j,tm,col⟩)
    · unfold bit at be
      unfold slot at col
      have eq : i=j := p.injective (Fin.ext (by omega))
      subst j
      have := tick_eq p i
      omega
    · unfold bit at be
      unfold slot at col
      have eq : i=j := p.injective (Fin.ext (by omega))
      subst j
      have := tick_eq p i
      omega
  · rintro rfl
    have h := tick_eq p i
    rcases be with rfl|rfl
    · exact Or.inl ⟨i,h,by unfold slot; omega⟩
    · exact Or.inr ⟨i,h,by unfold slot; omega⟩

theorem x_misses (p : Perm q) (t : Nat) (none : ¬marked q (originX b q) z) :
    ¬onX (marks q p b t) (z-2*(t:Int)) := by
  rintro (⟨j,tm,col⟩|⟨j,tm,col⟩)
  · exact none ⟨j,0,Or.inl rfl,by unfold slot originX; omega⟩
  · exact none ⟨j,1,Or.inr rfl,by unfold slot originX; omega⟩

theorem y_misses (p : Perm q) (t : Nat) (none : ¬marked q b z) :
    ¬onY (marks q p b t) z := by
  rintro (⟨j,_,col⟩|⟨j,_,col⟩)
  · exact none ⟨p.to j,0,Or.inl rfl,by unfold slot; omega⟩
  · exact none ⟨p.to j,1,Or.inr rfl,by unfold slot; omega⟩

theorem exch_x (X Y : Int) (P : Int → Prop) (z : Int) :
    exchange X Y P (X,z) =
      if P (z-1) ∨ P (z-2) then (⟨(Y,z-1),2⟩:Token) else ⟨(X,z-2),2⟩ := by
  simp [exchange]

theorem exch_y (ne : X≠Y) (P : Int → Prop) (z : Int) :
    exchange X Y P (Y,z) =
      if P z ∨ P (z-1) then (⟨(X,z-1),2⟩:Token) else ⟨(Y,z),0⟩ := by
  simp [exchange,Ne.symm ne]

theorem exch_other (nx : e≠X) (ny : e≠Y) (P : Int → Prop) (z : Int) :
    exchange X Y P (e,z) = ⟨(e,z),0⟩ := by simp [exchange,nx,ny]

end Geo
