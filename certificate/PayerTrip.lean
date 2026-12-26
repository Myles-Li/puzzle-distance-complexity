-- SPDX-License-Identifier: MIT
-- 在道路点 P 空格在场的那一刻，绕入任一带的一扇门，再从同一扇门回来。
import PayerRings
open ClearRows
namespace Geo.Comb
open Nest Payer
variable {n k h j i : Nat} {e : Int} {v : XY}

theorem gate_inside (hj : j≤h) (hi : i<k) : region n k h (gateAt n j i) := by
  simp only [region,gateAt,local_actual]
  exact port_here hj hi

theorem foot_outside (n j i k h : Nat) : ¬region n k h (foot n j i) := by
  simp only [region,foot,local_actual]
  exact floor_off j i k h

theorem region_valid (room : Room n k h e) (inside : region n k h v) :
    InBoard n v ∧ v≠((n:Int),(n:Int)) ∧ e<v.1 := by
  have hv := room.valid inside
  rwa [actual_local] at hv

def enter (n j i : Nat) :=
  compose (line (foot n j i) (gateAt n j i)) (line (gateAt n j i) (corner n j i))
def depart (n j i : Nat) :=
  compose (line (above n j i) (gateAt n j i)) (line (gateAt n j i) (foot n j i))

theorem pa (n j i : Nat) : Adj (foot n j i) (gateAt n j i) := by
  exact actual_adj (by simp [Adj,floor,port]; omega)
theorem ab (n j i : Nat) : Adj (gateAt n j i) (corner n j i) := by
  exact actual_adj (by simp [Adj,port,lower]; omega)
theorem ca (n j i : Nat) : Adj (above n j i) (gateAt n j i) := by
  exact actual_adj (by simp [Adj,port,east]; omega)
theorem ap (n j i : Nat) : Adj (gateAt n j i) (foot n j i) := flip_adj (pa _ _ _)

theorem sound_enter (room : Room n k h e) (hj : j≤h) (hi : i<k) :
    Sound n (foot n j i) (corner n j i) (enter n j i) := by
  apply Sound.join (b:=gateAt n j i)
  · exact sound_step (room.valid (port_here hj hi)).1 (pa n j i)
  exact sound_step (room.valid (by simp only [lower,zone];omega)).1 (ab n j i)

theorem sound_depart (room : Room n k h e) (hj : j≤h) (hi : i<k) :
    Sound n (above n j i) (foot n j i) (depart n j i) := by
  apply Sound.join (b:=gateAt n j i)
  · exact sound_step (room.valid (port_here hj hi)).1 (ca n j i)
  obtain ⟨_,left,low,high⟩ := room
  exact @sound_step n _ _ (by simp only [InBoard,foot,actual,floor];omega) (ap n j i)

theorem in_moves (n j i : Nat) :
    enter n j i (gateAt n j i)=⟨foot n j i,1⟩ ∧
    enter n j i (corner n j i)=⟨gateAt n j i,1⟩ := by
  have drop : foot n j i≠corner n j i := fun eq => by
    have := actual_inj eq
    simp [floor,lower] at this
  have da : corner n j i≠gateAt n j i := fun eq => by
    have := actual_inj eq
    simp [lower,port] at this
  simp [enter,compose,line_adj (pa n j i),line_adj (ab n j i),drop,da]

theorem out_moves (n j i : Nat) :
    depart n j i (foot n j i)=⟨gateAt n j i,1⟩ ∧
    depart n j i (gateAt n j i)=⟨above n j i,1⟩ := by
  have fa : foot n j i≠gateAt n j i := fun eq => by
    have := actual_inj eq
    simp [floor,port] at this
  have cf : above n j i≠foot n j i := fun eq => by
    have := actual_inj eq
    simp [east,floor] at this
  simp [depart,compose,line_adj (ca n j i),line_adj (ap n j i),fa,cf]

namespace Loom
variable (l : Loom n k h)
def circles (j i : Nat) := compose (l.p.cut (corner n j i)) (l.s.cut (crossAt n j i))
def leave (j i : Nat) := compose (l.circles j i) (depart n j i)
def trip (j i : Nat) := compose (enter n j i) (l.leave j i)

theorem sound_circles (hj : j≤h) (hi : i<k) :
    Sound n (corner n j i) (above n j i) (l.circles j i) := by
  obtain ⟨_,ha,a,b⟩ := l.first j hj i hi
  obtain ⟨_,hc,c,d⟩ := l.second j hj i hi
  apply Sound.join (b:=crossAt n j i)
  · have x := @Ring.sound_cut n l.p _ ha
    rwa [a,b] at x
  have x := @Ring.sound_cut n l.s _ hc
  rwa [c,d] at x

theorem sound_leave (room : Room n k h e) (hj : j≤h) (hi : i<k) :
    Sound n (corner n j i) (foot n j i) (l.leave j i) := by
  apply Sound.join (b:=above n j i)
  · exact l.sound_circles hj hi
  exact sound_depart room hj hi

theorem branch (hj : j≤h) (hi : i<k) (off : v≠corner n j i) : l.circles j i v=l.net v := by
  obtain ⟨_,ha,left,right⟩ := l.first j hj i hi
  have skip : (l.p.spin v).pos≠crossAt n j i := by
    rw [← right]
    exact l.p.missing ha (by rwa [left])
  simp only [circles,net,compose,Ring.cut,if_neg off,if_neg skip]

theorem trip_moves (hj : j≤h) (hi : i<k) (ne : v≠foot n j i) :
    l.trip j i v=if v=gateAt n j i then ⟨v,2⟩ else l.net v := by
  have drop : foot n j i≠corner n j i := fun eq => by
    have := actual_inj eq
    simp [floor,lower] at this
  have fa : gateAt n j i≠corner n j i := fun eq => by
    have := actual_inj eq
    simp [port,lower] at this
  by_cases isF : v=gateAt n j i
  · subst v
    have rest := l.branch hj hi drop
    rw [l.net_out (foot_outside _ _ _ _ _)] at rest
    simp only [trip,leave,compose,(in_moves n j i).1,rest,(out_moves n j i).1,if_true]
  rw [if_neg isF]
  by_cases isD : v=corner n j i
  · subst v
    have rest := l.branch hj hi fa
    rw [l.net_fixes] at rest
    simp only [trip,leave,compose,(in_moves n j i).2,rest,(out_moves n j i).2,l.net_moves hj hi]
  have idle : enter n j i v=⟨v,0⟩ := by
    simp [enter,compose,line_adj (pa n j i),line_adj (ab n j i),isF,isD]
  have outE : (l.net v).pos≠gateAt n j i := by
    rcases l.p.move v with h1|h1
    · rcases l.s.move v with h2|h2
      · simpa only [net,compose,h1,h2] using isF
      simp only [net,compose,h1]
      exact fun eq => l.skips2 j i (eq ▸ h2.2.1)
    rcases l.s.move (l.p.spin v).pos with h2|h2
    · simp only [net,compose,h2]
      exact fun eq => l.skips1 j i (eq ▸ h1.2.1)
    exact fun eq => l.skips2 j i (eq ▸ h2.2.1)
  have outP : (l.net v).pos≠foot n j i := by
    by_cases mem : region n k h v
    · exact fun eq => foot_outside n j i k h (eq ▸ l.net_in mem)
    rw [l.net_out mem]
    exact ne
  rw [trip,idle_before idle,leave]
  apply Eq.trans _ (l.branch hj hi isD)
  apply idle_after
  rw [l.branch hj hi isD]
  simp [depart,compose,line_adj (ca n j i),line_adj (ap n j i),outE,outP]

#print axioms region_valid
#print axioms sound_enter
#print axioms sound_leave
#print axioms trip_moves

end Loom
end Geo.Comb
