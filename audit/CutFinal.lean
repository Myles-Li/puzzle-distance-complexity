-- SPDX-License-Identifier: MIT
-- 定理13和推论14的长度下界。在整数形式下保留误差严格小于承诺间隙的输入条件。
import CutCurves
set_option maxHeartbeats 1600000
namespace LiteralLength

def Computes (A B : Digits) (D : Int → Int) (neg : Bool) (m t : Nat) :=
  ∀ k w, Group 0 m k w →
    ((if neg then ¬D (A.out w)≤B.out w else D (A.out w)≤B.out w) ↔ k≤t)

def program (A B : Digits) (D : Int → Int) (neg : Bool) (m : Nat) : Query where
  F := A.line
  G := B.line
  s := A.len
  u := B.len
  m := m
  N := A.out []
  K := B.out []
  D := fun x => sign neg*D x
  b := sign neg

variable {A B : Digits} {D : Int → Int} {m t b : Nat} {neg : Bool}

theorem Computes.cross (p : Computes A B D neg m t) :
    (program A B D neg m).Cross t := by
  intro v w hv hw
  have h := (p t v hv).mpr (Nat.le_refl _)
  have g : ¬(if neg then ¬D (A.out w)≤B.out w else D (A.out w)≤B.out w) := fun z => Nat.not_succ_le_self t ((p (t+1) w hw).mp z)
  simp only [Query.test,Query.side,Query.budget,program,←Digits.formula _ hv.2.1,
    ←Digits.formula _ hw.2.1]
  cases neg <;>simp only [sign,Bool.false_eq_true,if_true,if_false,
      Int.neg_mul,Int.one_mul] at * <;>omega

theorem projection_bound (p : Computes A B D neg m t)
    (pos : 1≤t) (room : t+2≤m) (P : Query.Pieces (program A B D neg m) m b) :
    let q := activeCount A.line A.len m
    m≤q+2 ∧ q≤A.len ∧ ∀ r, 2≤r → r≤q →
    choose (q-r) (t-1)<2*b ∨ (r-5)*(r-4)≤64*(A.len+B.len) :=
  Query.trade p.cross pos room (sign_nz neg) P

theorem central_length (p : Computes A B D neg m t)
    (large : 32≤m) (left : 2*t≤m) (right : m≤2*t+2)
    (h : ∀ L U, Rising D L U) : m*m≤1024*(A.len+B.len) :=
  Query.center p.cross large left right (sign_nz neg) (shape_sign neg h)

theorem product_length (e : Int) (p : Computes A B (fun x => e*x) neg m t)
    (large : 32≤m) (left : 2*t≤m) (right : m≤2*t+2) :
    m*m≤1024*(A.len+B.len) :=
  central_length p large left right (linear_rising e)

def Stable (A B : Digits) (D : Int → Int) (m : Nat) :=
  ∀ k w, Group 0 m k w →
  (D (A.out w)-(A.out w)^3).natAbs < (D (A.out w)-B.out w).natAbs

theorem cubic_length (p : Computes A B D neg m t)
    (large : 32≤m) (left : 2*t≤m) (right : m≤2*t+2) (gap : Stable A B D m) :
    m*m≤1024*(A.len+B.len) := by
  have q : Computes A B cube neg m t := by
    intro k w valid
    have g := gap k w valid
    have ok := p k w valid
    have nz := A.nonnegative w
    simp only [cube,if_neg (by omega : ¬A.out w<0)]
    cases neg <;> simp only [Bool.false_eq_true,if_true,if_false] at ok ⊢ <;>omega
  exact central_length q large left right cube_rising

end LiteralLength
#print axioms LiteralLength.projection_bound
#print axioms LiteralLength.product_length
#print axioms LiteralLength.cubic_length
