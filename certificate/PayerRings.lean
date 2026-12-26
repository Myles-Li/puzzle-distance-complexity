-- SPDX-License-Identifier: MIT
-- 共同置换是两圈依次平移。相交点都不是邻点，且边界外的一步不能让内部牌更接近去向。
import PayerRed
import PayerBlue
import PayerTravel
open ClearRows
namespace Geo.Comb
open Payer

def foot (n j i : Nat) := actual n (floor j i)
def gateAt (n j i : Nat) := actual n (port j i)
def corner (n j i : Nat) := actual n (lower j i)
def crossAt (n j i : Nat) := actual n (hit j i)
def above (n j i : Nat) := actual n (east j i)

structure Loom (n k h : Nat) where
  p : Ring n
  s : Ring n
  red_support : ∀ v, p.Image v → red k h (localAt n v)
  blue_support : ∀ v, s.Image v → blue k h (localAt n v)
  first : ∀ j, j≤h → ∀ i, i<k → ∃ d, d<p.count ∧
    p.point d=corner n j i ∧ p.point (p.next d)=crossAt n j i
  second : ∀ j, j≤h → ∀ i, i<k → ∃ d, d<s.count ∧
    s.point d=crossAt n j i ∧ s.point (s.next d)=above n j i

variable {n k h : Nat} {e : Int} {v u w z : XY}

theorem loom_available (room : Room n k h e) : Nonempty (Loom n k h) := by
  obtain ⟨a,inside,one⟩ := red_chain room.enough h
  obtain ⟨b,within,two⟩ := blue_chain k h
  have fa : a.Fits n := fun _ mem => (room.valid (red_in (inside _ mem))).1
  have fb : b.Fits n := fun _ mem => (room.valid (blue_in (within _ mem))).1
  refine ⟨⟨a.close fa (by simp [Adj]),b.close fb (by simp [Adj]),?_,?_,?_,?_⟩⟩
  · exact fun _ mem => inside _ (Arc.closed_has mem)
  · exact fun _ mem => within _ (Arc.closed_has mem)
  · exact fun j hj i hi => Arc.closed_step (one j hj i hi)
  exact fun j hj i hi => Arc.closed_step (two j hj i hi)

theorem adjacent_fence (step : Adj u v) (next : Adj w v) (ne : u≠w) :
    md w u=md w v+1 := by
  have := pair_md (flip_adj next) step (Ne.symm ne)
  rw [this,step_md (flip_adj next)]

theorem buffered_fence (step : Adj u v) (a : Adj z v) (b : Adj w z) (ne : v≠w)
    (mid : central k h (localAt n z)) (out : ¬region n k h u) :
    md w u=md w v+1 := by
  have far : ¬ ((z.1-1≤u.1 ∧ u.1≤z.1+1) ∧ (z.2-1≤u.2 ∧ u.2≤z.2+1)) := by
    intro near
    exact out (buffer mid (by simp only [localAt];omega) (by simp only [localAt];omega))
  have diff : ¬(v.1=w.1 ∧ v.2=w.2) := fun h => ne (Prod.ext h.1 h.2)
  rw [pair_md (flip_adj b) (flip_adj a) (Ne.symm ne)]
  unfold Adj at step a b
  unfold md
  omega

namespace Loom
variable (l : Loom n k h) {j i : Nat}
def net := compose l.p.spin l.s.spin
theorem first_in (mem : l.p.Image v) : region n k h v := red_in (l.red_support _ mem)
theorem second_in (mem : l.s.Image v) : region n k h v := blue_in (l.blue_support _ mem)
theorem center (a : l.p.Image v) (b : l.s.Image v) : central k h (localAt n v) :=
  meet (l.red_support _ a) (l.blue_support _ b)

theorem skips1 (j i : Nat) : ¬l.p.Image (gateAt n j i) := by
  intro mem
  have := l.red_support _ mem
  rw [gateAt,local_actual] at this
  exact (port_clear _ _ _ _).1 this

theorem skips2 (j i : Nat) : ¬l.s.Image (gateAt n j i) := by
  intro mem
  have := l.blue_support _ mem
  rw [gateAt,local_actual] at this
  exact (port_clear _ _ _ _).2 this

theorem no_return (a : l.p.Image v) (b : l.p.Image z) (c : l.s.Image z) (d : l.s.Image w)
    (step : Adj z v) : v≠w := by
  intro eq
  subst w
  exact central_gap (l.center b c) (l.center a d) (local_adj step)

theorem exact_pay (v : XY) : (l.net v).cost=md v (l.net v).pos := by
  unfold net compose
  rcases l.p.move v with first|⟨ip,op,e,pay⟩
  · rw [first]
    dsimp only
    rcases l.s.move v with second|⟨_,_,f,due⟩
    · simp [second,md]
    rw [step_md f,due]
  rcases l.s.move (l.p.spin v).pos with second|⟨iq,oq,f,due⟩
  · rw [second,pay]
    exact (step_md e).symm
  rw [pair_md e f (l.no_return ip op iq oq e),pay,due]

theorem fence (out : ¬region n k h u) (step : Adj u v) :
    md (l.net v).pos u=md (l.net v).pos v+1 := by
  unfold net compose
  rcases l.p.move v with first|⟨ip,op,e,_⟩
  · rw [first]
    dsimp only
    rcases l.s.move v with second|⟨_,oq,f,_⟩
    · rw [second]
      simp only [step_md step]
      simp [md]
    exact adjacent_fence step f (fun eq => out (eq.symm ▸ l.second_in oq))
  rcases l.s.move (l.p.spin v).pos with second|⟨iq,oq,f,_⟩
  · rw [second]
    exact adjacent_fence step e (fun eq => out (eq.symm ▸ l.first_in op))
  exact buffered_fence step e f (l.no_return ip op iq oq e) (l.center op iq) out

theorem net_out (out : ¬region n k h v) : l.net v=⟨v,0⟩ := by
  have first := l.p.free (fun hv => out (l.first_in hv))
  have second := l.s.free (fun hv => out (l.second_in hv))
  simp [net,compose,first,second]

theorem net_in (inside : region n k h v) : region n k h (l.net v).pos := by
  have after : region n k h (l.p.spin v).pos := by
    rcases l.p.move v with idle|hit
    · rw [idle]
      exact inside
    exact l.first_in hit.2.1
  unfold net compose
  dsimp only
  rcases l.s.move (l.p.spin v).pos with idle|hit
  · rw [idle]
    exact after
  exact l.second_in hit.2.1

theorem first_move (hj : j≤h) (hi : i<k) :
    l.p.spin (corner n j i)=⟨crossAt n j i,1⟩ := by
  obtain ⟨d,ha,p,q⟩ := l.first j hj i hi
  rw [← p,l.p.hit ha,q]

theorem second_move (hj : j≤h) (hi : i<k) :
    l.s.spin (crossAt n j i)=⟨above n j i,1⟩ := by
  obtain ⟨d,ha,p,q⟩ := l.second j hj i hi
  rw [← p,l.s.hit ha,q]

theorem net_moves (hj : j≤h) (hi : i<k) : l.net (corner n j i)=⟨above n j i,2⟩ := by
  simp only [net,compose,l.first_move hj hi,l.second_move hj hi]

theorem net_fixes (j i : Nat) : l.net (gateAt n j i)=⟨gateAt n j i,0⟩ := by
  simp [net,compose,l.p.free (l.skips1 j i),l.s.free (l.skips2 j i)]

#print axioms loom_available
#print axioms buffered_fence
#print axioms exact_pay
#print axioms fence
#print axioms net_in
#print axioms net_moves
#print axioms net_fixes

end Loom
end Geo.Comb
