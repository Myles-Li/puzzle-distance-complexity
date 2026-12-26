-- SPDX-License-Identifier: MIT
-- 有效的输入阈值。比较值随最终盘面的边长或曼哈顿和变化，构造过程无需求真值。
import SnakeRelative
import PadRatio
namespace MDFlow.Input.Pair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1750000
set_option maxRecDepth 4000
variable {f g : Raw} (u : Three f) (v : Three g)

theorem function_side (N : Nat) (s : 4*(duo u v).side≤N) (h : Nat → Nat)
    (pos : 1≤h N) (upper : 256*(h N-1)≤N*N) :
    let E := enlarged u v N (h N-1) s upper
    (E.optimal (E.sum+2*h E.N) ↔ Sat f ∧ ¬Sat g) ∧
    Track E.board E.word (rowGoal E.N) ∧ E.word.length=E.sum+2*h E.N+2 := by
  let E := enlarged u v N (h N-1) s upper
  have e : h E.N=E.t+1 := (Nat.sub_add_cancel pos).symm
  have ok := absolute u v E
  have backup := yes_word u v E
  rw [←e] at ok backup
  exact ⟨ok,backup⟩

theorem function_mass (h : Nat → Nat) (pos : 1≤h (duo u v).M) :
    let B := duo u v
    let t := h B.M-1
    let M := Geo.score (B.side+t) (B.framed t)
    let w := MDPad.framed B.side t B.supplied
    (B.frameOptimal t (M+2*h M) ↔ Sat f ∧ ¬Sat g) ∧
    Track (B.framed t) w (rowGoal (B.side+t)) ∧ w.length=M+2*h M+2 := by
  let B := duo u v
  let t := h B.M-1
  have m : Geo.score (B.side+t) (B.framed t)=B.M := score t B.board
  have w := B.padded_supply t
  have eq : B.M+2*h B.M=B.M+2*t+2*1 := by
    have p : 1≤h B.M := pos
    dsimp only [t]
    omega
  dsimp only
  rw [m,eq]
  refine ⟨(B.padded_iff t 1).trans (error_iff u v),w.1,?_⟩
  rw [w.2]

theorem presented (a b : Nat) (p : 0<a) (q : 0<b) :
    let B := copies u v b q
    let t := reach u v a b q
    let M := Geo.score (B.side+t) (B.framed t)
    let w := MDPad.framed B.side t B.supplied
    Filled (B.side+t) (B.framed t) ∧ (B.framed t).2=corner (B.side+t) ∧
      (∀ i, Geo.weight (rowGoal (B.side+t)) (B.framed t) i≤2) ∧
      Track (B.framed t) w (rowGoal (B.side+t)) ∧ w.length=M+a*M/b+2*b := by
  let B := copies u v b q
  let t := reach u v a b q
  have m : Geo.score (B.side+t) (B.framed t)=B.M := score t B.board
  have h : a*B.M/b=2*t+2*b := allowance u v a b p q
  dsimp only
  refine ⟨pad_full t B.result.full B.result.blank,rfl,
    pad_short t B.board _ B.result.short,(B.padded_supply t).1,?_⟩
  rw [m,h,(B.padded_supply t).2]
  omega

#print axioms function_side
#print axioms function_mass
#print axioms presented
end MDFlow.Input.Pair
