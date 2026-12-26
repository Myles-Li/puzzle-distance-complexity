-- SPDX-License-Identifier: MIT
-- 两次暂停之间只有 X 等四格上原有的数字发生移动。横纵各有两张，且中间格 C 未动。
import PayerBreak
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis
variable {n k h j i a d m : Nat} {e : Int} {v : XY} {l : Loom n k h}
  {r : Road n k h e} {x y : Normal n}

structure Pause (r : Road n k h e) (l : Loom n k h) (j i d a : Nat) (x y : Normal n) : Prop where
  room : Room n k h e
  band : j≤h
  tooth : i+1<k
  slot : d<r.endIdx
  peak : Peak l j i a
  left : Filled n x
  right : Filled n y
  atX : x.2=seat n j i 0
  atY : y.2=seat n j i 4
  before : ∀ α,y.1 α=(till r l j i d a ((rowGoal n).1 α)).pos
  after : ∀ α,x.1 α=(l.p.descent a 4 (y.1 α)).pos

namespace Pause
variable (p : Pause r l j i d a x y)

theorem origin (p : Pause r l j i d a x y) (inside : window n j i v) :
    ∃ α, (rowGoal n).1 α=v := by
  have ok := region_valid p.room (window_in p.band p.tooth inside)
  have pos := p.room.left
  exact (goal_full (by omega)).2 _ ok.1 ok.2.1

theorem fixed (p : Pause r l j i d a x y) (hm : m<4) {α : Number n}
    (src : (rowGoal n).1 α=seat n j i m) : y.1 α=seat n j i m := by
  rw [p.before,src,p.peak.seat_still p.band p.tooth p.slot hm]

theorem shifted (p : Pause r l j i d a x y) (hm : m<4) {α : Number n}
    (src : (rowGoal n).1 α=seat n j i m) : x.1 α=seat n j i (m+1) := by
  rw [p.after,p.fixed hm src,p.peak.shift hm]

theorem unchanged (p : Pause r l j i d a x y) (α : Number n)
    (off : ¬window n j i ((rowGoal n).1 α)) :
    x.1 α=y.1 α ∧ x.1 α≠above n j i := by
  have fixed : x.1 α=y.1 α := by
    rw [p.after]
    have room := p.peak.count
    have avoid (m : Nat) (hm : m<4) : y.1 α≠l.p.loc a m := by
      rw [p.peak.loc (Nat.le_of_lt hm)]
      obtain ⟨β,src⟩ := p.origin (seat_mem n j i m)
      intro eq
      have id := p.right.1.unique _ _ (eq.trans (p.fixed hm src).symm)
      exact off (by rw [id,src];exact seat_mem _ _ _ _)
    rw [l.p.unchanged (by omega) (by omega) avoid]
  refine ⟨fixed,?_⟩
  rw [fixed]
  obtain ⟨β,src⟩ := p.origin (above_mem n j i)
  have stay : y.1 β=above n j i := by
    rw [p.before,src,p.peak.hollow p.band p.tooth p.slot]
  intro eq
  have id := p.right.1.unique _ _ (eq.trans stay.symm)
  exact off (by rw [id,src];exact above_mem _ _ _)

def spend (d : Bool) (n j i m : Nat) :=
  let u := seat n j i m
  let v := seat n j i (m+1)
  if d then (v.1-u.1).natAbs else (v.2-u.2).natAbs

theorem four (n j i : Nat) (d : Bool) :
    ∃ m w,m<4 ∧ w<4 ∧ m≠w ∧ 0<spend d n j i m ∧ 0<spend d n j i w := by
  cases d
  · refine ⟨1,2,by decide,by decide,by decide,?_⟩
    simp [spend,seat,actual,crest]
    omega
  refine ⟨0,3,by decide,by decide,by decide,?_⟩
  simp [spend,seat,actual,crest]
  omega

theorem pair (p : Pause r l j i d a x y) (b : Bool) :
    ∃ α β, α≠β ∧ window n j i ((rowGoal n).1 α) ∧ window n j i ((rowGoal n).1 β) ∧
      0<axis b x y α ∧ 0<axis b x y β := by
  obtain ⟨m,w,hm,hw,ne,fa,fb⟩ := four n j i b
  obtain ⟨α,src⟩ := p.origin (seat_mem n j i m)
  obtain ⟨β,tgt⟩ := p.origin (seat_mem n j i w)
  have diff : α≠β := by
    intro eq
    subst β
    exact ne (p.peak.unique (Nat.le_of_lt hm) (Nat.le_of_lt hw) (src.symm.trans tgt))
  refine ⟨α,β,diff,by rw [src];exact seat_mem _ _ _ _,by rw [tgt];exact seat_mem _ _ _ _,?_⟩
  cases b <;> simp [axis,mdV,mdH,budgetH,p.fixed hm src,p.fixed hw tgt,p.shifted hm src,p.shifted hw tgt,spend] at fa fb ⊢ <;> exact ⟨fa,fb⟩

theorem shortcut (p : Pause r l j i d a x y) :
    Shortcut n x y (above n j i) (window n j i) := by
  have ok := region_valid p.room (window_in p.band p.tooth (above_mem n j i))
  refine ⟨p.left,p.right,ok.1,?_,?_,p.unchanged,p.pair⟩
  · rw [p.atX]
    simp [Axis.horizontal,Adj,seat,actual,crest,above,east]
    omega
  rw [p.atY]
  simp [Axis.horizontal,Adj,seat,actual,crest,above,east]
  omega

#print axioms shifted
#print axioms unchanged
#print axioms pair
#print axioms shortcut

-- MARKER
end Pause
end Geo.Comb
