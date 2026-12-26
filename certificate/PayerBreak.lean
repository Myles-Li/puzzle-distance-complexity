-- SPDX-License-Identifier: MIT
-- 实际走法在主圈末四步的两端暂停。暂停期间屏蔽区域外的数字保持原位。
import PayerWindow
import PayerSlope
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis Nest
variable {n k h j i a d : Nat} {e : Int} {v : XY} {l : Loom n k h}
  {r : Road n k h e}

def till (r : Road n k h e) (l : Loom n k h) (j i d a : Nat) :=
  compose (first r j i d) (l.p.shoulder a)
def afterPeak (r : Road n k h e) (l : Loom n k h) (j i d : Nat) :=
  compose (compose (l.s.cut (crossAt n j i)) (depart n j i)) (r.run 0 d)

theorem Peak.till_sound (p : Peak l j i a) (room : Room n k h e) (hj : j≤h) (hi : i+1<k)
    (hd : d<r.endIdx) (atP : r.spot d=foot n j i) :
    Sound n (n,n) (seat n j i 4) (till r l j i d a) := by
  apply Sound.join (b:=corner n j i)
  · exact active _ room hj (by omega) hd atP
  have cut : Sound n (l.p.point a) (l.p.loc a 4) (l.p.shoulder a) :=
    l.p.shoulder_sound p.count
  rwa [p.start,p.loc (by decide)] at cut

theorem Peak.through (p : Peak l j i a) :
    Sound n (seat n j i 4) (seat n j i 0) (l.p.descent a 4) := by
  have cnt := p.count
  have cut : Sound n (l.p.loc a 4) (l.p.loc a 0) (l.p.descent a 4) :=
    l.p.descended (by omega) (by omega)
  rwa [p.loc (by decide : 4≤4),p.loc (by decide : 0≤4)] at cut

theorem afterPeak_sound (l : Loom n k h) (room : Room n k h e) (hj : j≤h) (hi : i+1<k)
    (hd : d<r.endIdx) (atP : r.spot d=foot n j i) :
    Sound n (seat n j i 0) (e,1) (afterPeak r l j i d) := by
  apply Sound.join (b:=foot n j i)
  · apply Sound.join (b:=above n j i)
    · obtain ⟨z,hz,c,f⟩ := l.second j hj i (by omega)
      rw [face_zero]
      have cut := @Ring.sound_cut n l.s _ hz
      rwa [c,f] at cut
    exact sound_depart room hj (by omega)
  have got := @Road.travel n k h d 0 e r (Nat.zero_le d) (Nat.lt_trans hd r.last_bound)
  rwa [atP,r.start] at got

theorem Peak.whole (p : Peak l j i a) (r : Road n k h e) (d : Nat) :
    compose (compose (till r l j i d a) (l.p.descent a 4)) (afterPeak r l j i d)=
    compose (first r j i d) (last r l j i d) := by
  rw [till,compose_assoc (first _ _ _ _),l.p.shoulder_cut p.count,p.start]
  simp only [last,Loom.leave,Loom.circles,afterPeak,compose_assoc]

theorem first_rest (hj : j≤h) (hi : i+1<k) (hd : d<r.endIdx)
    (inside : window n j i v) (off : v≠gateAt n j i ∧ v≠corner n j i) :
    first r j i d v=⟨v,0⟩ := by
  rw [first,idle_before (r.rest (Nat.le_of_lt hd) r.last_bound (window_in hj hi inside))]
  simp [enter,compose,line_adj (pa n j i),line_adj (ab n j i),off.1,off.2]

theorem Peak.seat_still (p : Peak l j i a) (hj : j≤h) (hi : i+1<k) (hd : d<r.endIdx)
    {m : Nat} (hm : m<4) :
    (till r l j i d a (seat n j i m)).pos=seat n j i m := by
  rw [till,idle_before (first_rest hj hi hd (seat_mem _ _ _ _) (seat_clear _ _ _ _)),
    ←p.loc (Nat.le_of_lt hm),l.p.shoulder_fixed p.count hm]

theorem Peak.hollow (p : Peak l j i a) (hj : j≤h) (hi : i+1<k) (hd : d<r.endIdx) :
    (till r l j i d a (above n j i)).pos=above n j i := by
  have diff : above n j i≠gateAt n j i ∧ above n j i≠corner n j i := by
    simp only [above,actual,east,gateAt,port,corner,lower,ne_eq,Prod.mk.injEq]
    omega
  rw [till,idle_before (first_rest hj hi hd (above_mem _ _ _) diff),
    l.p.shoulder_off p.count (above_off _ _ _)]

theorem Peak.lifted (p : Peak l j i a) (hj : j≤h) (hi : i+1<k) (hd : d<r.endIdx) :
    (till r l j i d a (gateAt n j i)).pos=foot n j i := by
  have moved : first r j i d (gateAt n j i)=⟨foot n j i,1⟩ := by
    rw [first,idle_before (r.rest (Nat.le_of_lt hd) r.last_bound
      (window_in hj hi (gate_mem _ _ _))),(in_moves n j i).1]
  have off : ¬l.p.Image (foot n j i) :=
    fun mem => foot_outside n j i k h (l.first_in mem)
  simp only [till,compose,moved,l.p.shoulder_off p.count off]

#print axioms Peak.till_sound
#print axioms Peak.through
#print axioms afterPeak_sound
#print axioms Peak.whole
#print axioms Peak.seat_still
#print axioms Peak.hollow
#print axioms Peak.lifted

-- MARKER
end Geo.Comb
