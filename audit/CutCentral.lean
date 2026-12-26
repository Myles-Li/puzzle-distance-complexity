-- SPDX-License-Identifier: MIT
-- 中央门限的显式二次常数，奇偶长度和两种平局约定同时适用。
import CutTransfer
set_option maxHeartbeats 1300000
namespace LiteralLength
variable {n k : Nat}

theorem choose_pos (h : k≤n) : 0<choose n k := by
  induction n generalizing k with
  | zero => rw [show k=0 by omega,choose];decide
  | succ n ih =>
    cases k with
    | zero => rw [choose]; decide
    | succ k => have := ih (by omega : k≤n);rw [choose];omega

theorem choose_many (lo : 0<k) (hi : k<n) : 2≤choose n k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose]
      have a := choose_pos (by omega : k+1≤n)
      have b := choose_pos (by omega : k≤n)
      omega

namespace Query
variable {X : Query} {t : Nat}

theorem center (cross : X.Cross t) (large : 32≤X.m)
    (left : 2*t≤X.m) (right : X.m≤2*t+2) (nz : X.b≠0)
    (geo : ∀ L U, Shape X.D L U) :
    X.m*X.m≤1024*(X.s+X.u) := by
  let P : Pieces X X.m 1 :=
    ⟨fun _ => 0,fun _ _ _ => Nat.le_refl _,fun _ _ _ => Nat.zero_lt_succ _,
     fun a b _ _ _ _ => geo a b⟩
  obtain ⟨many,_,hard⟩ := trade cross (by omega) (by omega) nz P
  rcases hard (t-2) (by omega) (by omega) with short|bound
  · have := choose_many (by omega : 0<t-1) (by omega : t-1<X.active-(t-2))
    omega
  have a := Nat.mul_le_mul (by omega : X.m≤4*(t-2-5)) (by omega : X.m≤4*(t-2-4))
  rw [Nat.mul_assoc,Nat.mul_left_comm (t-2-5) 4] at a
  omega

end Query
end LiteralLength
#print axioms LiteralLength.Query.center
