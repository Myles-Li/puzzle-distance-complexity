-- SPDX-License-Identifier: MIT
-- 对任何非负框宽，阶梯公式盘的最优超额恰增加其两倍。
import PadBatch
import PadMiddle
import PadWords
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
namespace MDFlow.Input.Batch
variable {k : Nat} (B : Batch k)

theorem padded_exact (t : Nat) : B.frameOptimal t (B.M+2*t+2*B.errors) := by
  refine ⟨B.frame_upper t,?_⟩
  intro q w
  obtain ⟨j,rfl⟩ := B.before_limit w
  by_cases h : j≤k
  · obtain ⟨U,V,l,p,c⟩ := middle t B.result.full B.result.blank B.result.short h w
    have z := B.lower_mid p
    omega
  have cap := B.ceiling
  omega

theorem padded_iff (t h : Nat) :
    B.frameOptimal t (B.M+2*t+2*h) ↔ B.errors=h := by
  constructor
  · intro q
    have a : B.M+2*t+2*h=B.M+2*t+2*B.errors :=
      Nat.le_antisymm (q.2 _ (B.padded_exact t).1) ((B.padded_exact t).2 _ q.1)
    omega
  intro e
  rw [←e]
  exact B.padded_exact t

theorem padded_supply (t : Nat) :
    Track (B.framed t) (MDPad.framed B.side t B.supplied) (rowGoal (B.side+t)) ∧
    (MDPad.framed B.side t B.supplied).length=B.M+2*t+2*k := by
  refine ⟨framed_path t B.result.full B.result.blank B.supplied_ok.1,?_⟩
  rw [framed_size,B.supplied_ok.2]
  omega

#print axioms padded_exact
#print axioms padded_supply
end MDFlow.Input.Batch

namespace MDFlow.Input.Pair
variable {f g : Raw} (u : Three f) (v : Three g)

def reach (a b : Nat) (q : 0<b) := a*half u v b q-b

theorem allowance (a b : Nat) (p : 0<a) (q : 0<b) :
    a*(copies u v b q).M/b=2*reach u v a b q+2*b := by
  have e : b≤a*half u v b q := by
    have h := Nat.mul_le_mul_right (half u v b q) p
    rw [Nat.one_mul] at h
    exact Nat.le_trans (large u v q) h
  rw [base_even,Nat.mul_right_comm 2 b,←Nat.mul_assoc a,Nat.mul_div_cancel _ q,
    Nat.mul_left_comm a 2]
  unfold reach
  omega

theorem percentage (a b : Nat) (p : 0<a) (q : 0<b) :
    let B := copies u v b q
    let t := reach u v a b q
    let M := Geo.score (B.side+t) (B.framed t)
    B.frameOptimal t (M+a*M/b) ↔ Sat f ∧ ¬Sat g := by
  let B := copies u v b q
  let t := reach u v a b q
  have m : Geo.score (B.side+t) (B.framed t)=B.M := score t B.board
  have c : a*B.M/b=2*t+2*b := allowance u v a b p q
  dsimp only
  rw [m,c,← Nat.add_assoc]
  exact (B.padded_iff t b).trans (difference u v q)

#print axioms percentage
end MDFlow.Input.Pair
