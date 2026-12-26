/-
SPDX-License-Identifier: MIT
非对角转移。沿合法边，下坡总计 a+b，反向上坡总计 a。
因此即使 a 为零也有整数形式的详细平衡等式。
-/
import HeatDirections
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n A B L mass h k j : Nat} {x y : Normal n} {ys : List (Normal n)}
  {f : Normal n → Nat}
variable {V : List (Normal n)} {a b : Nat}

theorem jump_legal (V : List (Normal n)) (a b : Nat) (e : RealEdge n x y) :
    jump V a b x y=if score n y<score n x then a+b else a := by
  have ne := edge_ne e
  by_cases fall : score n y<score n x <;>
    simp [jump,coeff,ne,accept,allow_iff,e,fall]

theorem jump_impossible (V : List (Normal n)) (a b : Nat)
    (ne : x≠y) (blocked : ¬RealEdge n x y) : jump V a b x y=0 := by
  simp [jump,coeff,ne,accept,allow_iff,blocked]

theorem balanced_down (V : List (Normal n)) (a b : Nat) (e : RealEdge n x y)
    (down : score n x=score n y+1) :
    a^(score n x)*(a+b)^(score n y)*jump V a b x y =
      a^(score n y)*(a+b)^(score n x)*jump V a b y x := by
  rw [jump_legal V a b e,jump_legal V a b (edge_rev e)]
  rw [if_pos (show score n y<score n x by omega),
      if_neg (show ¬ score n x<score n y by omega),down,Nat.pow_succ,Nat.pow_succ]
  ac_rfl

theorem balance (h : FullSet V) (a b : Nat) (mx : x∈V) (my : y∈V) :
    a^(score n x)*(a+b)^(score n y)*jump V a b x y =
      a^(score n y)*(a+b)^(score n x)*jump V a b y x := by
  have _ox := (h.2 x).mp mx
  have _oy := (h.2 y).mp my
  by_cases same : x=y
  · subst y;rfl
  by_cases e : RealEdge n x y
  · rcases no_flat e with down|up
    · exact balanced_down V a b e down
    exact (balanced_down V a b (edge_rev e) up).symm
  rw [jump_impossible V a b same e,
      jump_impossible V a b (Ne.symm same) (fun rev => e (edge_rev rev))]
  simp

theorem positive (h : FullSet V) (mx : x∈V) (my : y∈V) (p : 0<jump V a b x y) :
    x=y ∨ RealEdge n x y := by
  have _ox := (h.2 x).mp mx
  have _oy := (h.2 y).mp my
  by_cases same : x=y
  · exact .inl same
  right
  apply Classical.byContradiction
  intro blocked
  rw [jump_impossible V a b same blocked] at p
  omega

theorem frozen (h : FullSet V) (mx : x∈V) (my : y∈V) (p : 0<jump V 0 b x y) :
    score n y≤score n x := by
  rcases positive h mx my p with rfl|e
  · exact Nat.le_refl _
  rw [jump_legal V 0 b e] at p
  split at p <;> omega

#print axioms balance
#print axioms positive
#print axioms frozen
end Geo.Basin.Heat

