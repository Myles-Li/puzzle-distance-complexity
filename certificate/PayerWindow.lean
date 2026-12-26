-- SPDX-License-Identifier: MIT
-- 横向宽三格、纵向高三格的候选窗口。右端需再有一齿，故每带使用 k−1 个。
import PayerCrest
import PayerHidden
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis
variable {n k h j i a m : Nat} {e : Int} {l : Loom n k h}

def window (n j i : Nat) (v : XY) :=
  4*(i:Int)+9≤v.2 ∧ v.2≤4*(i:Int)+11 ∧
  8*(j:Int)+2≤(n:Int)-v.1 ∧ (n:Int)-v.1≤8*(j:Int)+4

theorem window_unique {v : XY} {j' i' : Nat} (p : window n j i v)
    (q : window n j' i' v) : j=j' ∧ i=i' := by
  unfold window at *
  omega

theorem window_in (hj : j≤h) (hi : i+1<k) {v : XY} (m : window n j i v) :
    region n k h v := by
  unfold window at m
  simp only [region,zone,localAt]
  omega

theorem gate_mem (n j i : Nat) : window n j i (gateAt n j i) := by
  simp only [window,gateAt,actual,port]
  omega

theorem above_mem (n j i : Nat) : window n j i (above n j i) := by
  simp only [window,above,actual,east]
  omega

theorem seat_mem (n j i m : Nat) : window n j i (seat n j i m) := by
  simp only [window,seat,actual,crest]
  split <;> repeat' first | split | omega

theorem seat_clear (n j i m : Nat) : seat n j i m≠gateAt n j i ∧ seat n j i m≠corner n j i := by
  simp only [seat,actual,crest,gateAt,corner,port,lower,ne_eq,Prod.mk.injEq]
  split <;> repeat' first | split | omega

theorem above_off (l : Loom n k h) (j i : Nat) : ¬l.p.Image (above n j i) := by
  intro m
  have used := l.red_support _ m
  rw [above,local_actual] at used
  simp only [red,east] at used
  omega

structure Peak (l : Loom n k h) (j i a : Nat) : Prop where
  count : a+5<l.p.count
  start : l.p.point a=corner n j i
  seats : ∀ m,m≤4 → l.p.point (a+1+m)=seat n j i m

theorem Teeth.find (t : Teeth l) (hj : j≤h) (hi : i+1<k) :
    ∃ a,Peak l j i a := by
  obtain ⟨a,sz,eq,s⟩ := t j hj i hi
  exact ⟨_,sz,eq,s⟩

theorem Peak.loc (p : Peak l j i a) (hm : m≤4) : l.p.loc a m=seat n j i m := by
  have high := p.count
  rw [Ring.loc,Ring.roll,if_pos (by omega),show a+m+1=a+1+m by omega,p.seats _ hm]

theorem Peak.unique (p : Peak l j i a) {d b : Nat} (hd : d≤4) (hb : b≤4)
    (eq : seat n j i d=seat n j i b) : d=b := by
  have high := p.count
  apply l.p.roll_unique (a:=a) (by omega) (by omega) (by omega)
  rwa [p.loc hd,p.loc hb]

theorem Peak.shift (p : Peak l j i a) (hm : m<4) :
    l.p.descent a 4 (seat n j i m)=⟨seat n j i (m+1),1⟩ := by
  have high := p.count
  have h := l.p.changed (a:=a) (by omega) (by omega) hm
  rwa [p.loc (Nat.le_of_lt hm),p.loc (by omega)] at h

#print axioms window_unique
#print axioms seat_mem
#print axioms above_off
#print axioms Peak.loc
#print axioms Peak.shift

-- MARKER
end Geo.Comb
