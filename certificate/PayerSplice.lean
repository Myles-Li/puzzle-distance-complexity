-- SPDX-License-Identifier: MIT
-- 将闭合的两圈游程准确插入外部道路。抵达 P 时没有数字占据 P，这是插入可用的关键。
import PayerTrip
open ClearRows
namespace Geo.Comb
open Nest
variable {n k h j i d : Nat} {e : Int} {v : XY} (r : Road n k h e) (l : Loom n k h)

def send (v : XY) := (compose l.net r.base v).pos
def first (j i d : Nat) := compose (r.run d r.endIdx) (enter n j i)
def last (j i d : Nat) := compose (l.leave j i) (r.run 0 d)

theorem send_in (on : region n k h v) : send r l v=(l.net v).pos := by
  rw [send,idle_after (r.base_idle (l.net_in on))]

theorem send_out (off : ¬region n k h v) : send r l v=(r.base v).pos := by
  rw [send,idle_before (l.net_out off)]

theorem active (room : Room n k h e) (hj : j≤h) (hi : i<k) (hd : d<r.endIdx)
    (atP : r.spot d=foot n j i) :
    Sound n (n,n) (corner n j i) (first r j i d) := by
  apply Sound.join (b:=foot n j i)
  · have got := @Road.travel n k h _ _ e r (Nat.le_of_lt hd) r.last_bound
    rwa [atP,r.last] at got
  exact sound_enter room hj hi

theorem return_to_road (room : Room n k h e) (hj : j≤h) (hi : i<k) (hd : d<r.endIdx)
    (atP : r.spot d=foot n j i) :
    Sound n (corner n j i) (e,1) (last r l j i d) := by
  apply Sound.join (b:=foot n j i)
  · exact l.sound_leave room hj hi
  have got := @Road.travel n k h d 0 e r (Nat.zero_le d) (Nat.lt_trans hd r.last_bound)
  rwa [atP,r.start] at got

theorem gate_left (hj : j≤h) (hi : i<k) (hd : d<r.endIdx) :
    (first r j i d (gateAt n j i)).pos≠gateAt n j i := by
  rw [first,idle_before (r.rest (Nat.le_of_lt hd) r.last_bound (gate_inside hj hi)),(in_moves n j i).1]
  change foot n j i≠gateAt n j i
  exact fun eq => foot_outside n j i k h (eq.symm ▸ gate_inside hj hi)

theorem in_cost (hj : j≤h) (hi : i<k) (hd : d<r.endIdx) (on : region n k h v) :
    compose (first r j i d) (last r l j i d) v=
      if v=gateAt n j i then ⟨v,2⟩ else l.net v := by
  have diff : v≠foot n j i := fun eq => foot_outside n j i k h (eq ▸ on)
  rw [first,last,compose_assoc,← compose_assoc (enter n j i),← Loom.trip,
      idle_before (r.rest (Nat.le_of_lt hd) r.last_bound on)]
  apply Eq.trans _ (l.trip_moves hj hi diff)
  apply idle_after
  apply r.rest (Nat.zero_le _) (Nat.lt_trans hd r.last_bound)
  rw [l.trip_moves hj hi diff]
  split
  · exact on
  exact l.net_in on

theorem out_cost (hj : j≤h) (hi : i<k) (hd : d<r.endIdx)
    (atP : r.spot d=foot n j i) (off : ¬region n k h v) :
    compose (first r j i d) (last r l j i d) v=r.base v := by
  have diff := r.vacant hd r.last_bound v
  rw [atP] at diff
  have out := r.exterior (Nat.le_of_lt hd) r.last_bound off
  have miss : (r.run d r.endIdx v).pos≠gateAt n j i :=
    fun eq => out (eq.symm ▸ gate_inside hj hi)
  have idle := l.trip_moves hj hi diff
  rw [if_neg miss,l.net_out out] at idle
  rw [first,last,compose_assoc,← compose_assoc (enter n j i),← Loom.trip,
    ← compose_assoc,Road.base,← r.split_run (Nat.le_of_lt hd)]
  simp only [compose,idle,Nat.add_zero]

theorem bill (room : Room n k h e) (hj : j≤h) (hi : i<k) (hd : d<r.endIdx)
    (atP : r.spot d=foot n j i) (v : XY) :
    (compose (first r j i d) (last r l j i d) v).pos=send r l v ∧
    (compose (first r j i d) (last r l j i d) v).cost=md v (send r l v)+
      (if v=gateAt n j i then 2 else 0) ∧
    (send r l v=v ∨ (e≤v.1 ∧ e<(send r l v).1)) := by
  by_cases on : region n k h v
  · rw [in_cost r l hj hi hd on,send_in r l on]
    have src := (region_valid room on).2.2
    have tgt := (region_valid room (l.net_in on)).2.2
    by_cases gate : v=gateAt n j i
    · subst v
      simp [l.net_fixes,md]
    rw [if_neg gate,if_neg gate,Nat.add_zero]
    exact ⟨rfl,l.exact_pay v,.inr ⟨by omega,tgt⟩⟩
  have miss : v≠gateAt n j i := fun eq => on (eq.symm ▸ gate_inside hj hi)
  rw [out_cost r l hj hi hd atP on,send_out r l on,if_neg miss,Nat.add_zero]
  exact ⟨rfl,r.base_metric v⟩

#print axioms active
#print axioms return_to_road
#print axioms gate_left
#print axioms in_cost
#print axioms out_cost
#print axioms bill
end Geo.Comb
