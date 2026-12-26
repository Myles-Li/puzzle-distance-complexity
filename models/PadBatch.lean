-- SPDX-License-Identifier: MIT
-- 嵌入阶梯环的子盘与原盘外缘之间留出充足间隔。逐盘投影后统计独立的强制增距。
import PadProject
import SnakeRepeat
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {k D : Nat}

theorem interior_margin (i : Fin k) :
    D≤(i.val+1)*D ∧ (i.val+1)*D≤k*D ∧ D≤(k-i.val)*D ∧ (k-i.val)*D≤k*D := by
  have m (a : Nat) (lo : 1≤a) (hi : a≤k) : D≤a*D ∧ a*D≤k*D := by
    exact ⟨by simpa only [Nat.one_mul] using Nat.mul_le_mul_right D lo,
      Nat.mul_le_mul_right D hi⟩
  have x := m (i.val+1) (by omega) i.isLt
  have y := m (k-i.val) (by omega) (by omega)
  exact ⟨x.1,x.2,y⟩

theorem deep_make (n : Fin k → Nat) (D : Nat) (pos : 1≤k)
    (ok : ∀ i, 0<n i) (wide : ∀ i, n i+4*k+8≤D) (i : Fin k) :
    ((make n D pos ok wide).win i).Deep k := by
  intro p a z d
  change Old (n i) ((make n D pos ok wide).o i) p at a
  rw [make_gate] at a
  have m := interior_margin (D:=D) i
  have s := wide i
  have l := Snake.lower a
  rw [Grid.span_eq] at l
  unfold Geo.md at d
  rw [Grid.span_eq]
  refine ⟨?_,?_⟩
  · unfold InBoard
    omega
  intro h
  rw [h] at d
  unfold corner at d
  omega

end MDStair
namespace MDFlow.Input.Batch
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {k t : Nat} (B : Batch k)

theorem lower_mid {U V : Normal (B.side+t)} {l : List (Number B.side)}
    (p : Middle B.board t k U V l) : B.errors≤l.length := by
  let R := MDStair.make B.size B.step B.pos B.pos_size B.far
  have paint := (Ring.printed R.bare B.legal (Belt.index_fresh _)).1
  apply R.billOn (fun i => lost (B.forms i)) _ (Belt.index_fresh k) l
  intro i m b
  apply Classical.byContradiction
  intro off
  have safe : (R.win i).Quiet k l := fun j mem near => off ⟨j,mem,near⟩
  exact B.stops i b (Window.project (B.legal.full _) (B.legal.blank _) (paint.set m)
    (deep_make B.size B.step B.pos B.pos_size B.far i) safe p)

theorem nonzero : 0<B.M := by
  have h : B.M=4*(k*B.step)+mass B.group := B.result.score
  have b := B.pos
  have s := Nat.mul_pos b (show 0<B.step by unfold step; omega)
  omega

theorem ceiling : B.errors≤k := by
  have h := tally_cap (Belt.indices k) (fun i => lost (B.forms i))
  rw [size_indices] at h
  exact h

def framed (t : Nat) := MDPad.pad t B.board
def frameOptimal (t q : Nat) :=
  Exact (RealEdge (B.side+t)) (B.framed t) (rowGoal (B.side+t)) q

theorem frame_upper (t : Nat) :
    Walk (RealEdge (B.side+t)) (B.framed t) (B.M+2*t+2*B.errors) (rowGoal (B.side+t)) := by
  rw [show B.M+2*t+2*B.errors=B.M+2*B.errors+2*t by omega]
  exact extend t B.result.full B.result.blank B.result.best.1

theorem before_limit {q : Nat}
    (p : Walk (RealEdge (B.side+t)) (B.framed t) q (rowGoal (B.side+t))) :
    ∃ j, q=B.M+2*t+2*j := by
  have low : B.M+2*t≤q := (trim B.result.full B.result.blank B.nonzero p).1
  obtain ⟨j,h⟩ := parity p
  rw [Geo.zero_score,framed,score] at h
  change q+0=B.M+2*j at h
  exact ⟨j-t,by omega⟩

#print axioms lower_mid
#print axioms before_limit
end MDFlow.Input.Batch
