-- SPDX-License-Identifier: MIT
-- 普通滑块的一步必使曼哈顿和变化恰一。计入合法移动的数字牌，不计空格。
import MDTrail
import GeoMetric
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch OptimalSearch.MD Belt.Reversed Geo
namespace StandardMD
variable {n r D k : Nat} {S X Y : Normal n}

theorem jump (n : Nat) : UnitStep (RealEdge n) (score n) := by
  intro X Y edge
  obtain ⟨ok,_,near,move,i,hit⟩ := edge
  let a := weight (rowGoal n) X
  let b := weight (rowGoal n) Y
  have same (j : Number n) (diff : j≠i) : a j=b j := by
    have away : X.1 j≠Y.2 := fun eq => diff (ok.unique _ _ (eq.trans hit.symm))
    simp [a,b,weight,move,scatter,away]
  have balance := Belt.transfer a b _ (clean_labels n) i (complete_labels n i) same
  have land : Y.1 i=X.2 := by rw [move]; simp [scatter,hit]
  have shift : a i=b i+1 ∨ b i=a i+1 := by
    dsimp only [a,b,weight,md]
    rw [hit,land]
    unfold Adj at near
    omega
  change total ((labels n).map a)=total ((labels n).map b)+1 ∨
    total ((labels n).map b)=total ((labels n).map a)+1
  omega

theorem admissible (n : Nat) : Admissible (RealEdge n) (score n) 1 (rowGoal n) := by
  intro x d w
  rw [Nat.one_mul]
  exact score_le w

abbrev P (S : Normal n) (r : Nat) := Budget (RealEdge n) (score n) S r

theorem move_cost {es : List (Normal n × Normal n)}
    (p : Trail (RealEdge n) S k X es) :
    k+score n X=score n S+2*rises (score n) es := p.balance (jump n)

theorem gap (w : Walk (RealEdge n) S D (rowGoal n)) :
    ∃ r, D=score n S+2*r := parity (jump n) (zero_score n) w

theorem one : P S 1 X ↔ ∃ k, Walk (Descend (RealEdge n) (score n)) S k X :=
  Budget.one (jump n)

end StandardMD
#print axioms StandardMD.jump
#print axioms StandardMD.gap
#print axioms StandardMD.one
