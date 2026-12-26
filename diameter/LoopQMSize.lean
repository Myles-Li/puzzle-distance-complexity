-- SPDX-License-Identifier: MIT
-- 中心层编译点数的精确核算。每一层给出四条三槽约束，末两项的编号不可能相等。
import LoopQMiddle
import LoopQGSize
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}
open SAT (names)

theorem line_size (q d j : Nat) (b : Bool) (cs : Raw) :
    (names (lines q d j b cs)).length=(names cs).length+6 ∧
      lost (lines q d j b cs)=lost cs := by
  have rule_loss (v : Int) (p : Nat) (t : Bool) {w : Int} (neg : w<0) :
      loss (rule v p t w)=0 := by
    change (if (p : Int)=w then 1 else 0)=0
    rw [if_neg (by omega)]
  have arm_neg : arm j b<0 := by unfold arm Guard.helper Guard.flag; split <;> omega
  have gate_neg : gate (j+1)<0 := by unfold gate Guard.flag; omega
  rw [lines,names_step,names_step,lost,lost,rule_loss _ _ _ arm_neg,
      rule_loss _ _ _ gate_neg]
  simp only [rule,List.length_cons,List.length_nil]
  omega

theorem chain_size (q d k : Nat) :
    (names (chain q d k)).length=12*k+1 ∧ lost (chain q d k)=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [chain,(line_size _ _ _ _ _).1,(line_size _ _ _ _ _).1,
      (line_size _ _ _ _ _).2,(line_size _ _ _ _ _).2,ih.1,ih.2]; omega

theorem raw_size (cs : Raw) (q d : Nat) :
    (names (wrap cs q d)).length=3*cs.length+(names cs).length+12*dim q d+1 ∧
      lost (wrap cs q d)=lost cs := by
  rw [wrap,Guard.cat_names,Guard.cat_lost,(chain_size _ _ _).1,(chain_size _ _ _).2,
      (Guard.body_names _ _ _ _).1,(Guard.body_names _ _ _ _).2]
  omega

theorem exact_words (q d : Nat) {cs : Raw} (h : Three cs) :
    (net (wrap cs q d) (dim q d)).vs.length+9*lost cs =
      153*cs.length+21*(names cs).length+519*dim q d+93 := by
  have t := exact_count (dim q d) (three h q d)
  rw [length,(raw_size cs q d).1,(raw_size cs q d).2] at t
  omega

theorem growth (q d : Nat) {cs : Raw} (h : Three cs) :
    (net (wrap cs q d) (dim q d)).vs.length+87*q =
      (net cs q).vs.length + 108*cs.length+519*dim q d+66 := by
  have a := exact_words q d h
  have b := exact_count q h
  omega

theorem graph_bound (q d : Nat) {cs : Raw} (h : Three cs) :
    153*cs.length+519*dim q d+93≤(net (wrap cs q d) (dim q d)).vs.length ∧
    (net (wrap cs q d) (dim q d)).vs.length≤216*cs.length+519*dim q d+93 := by
  have a := growth q d h
  have e := sharp q h
  omega

theorem graph_match (cs : Raw) (q : Nat) (hd : 1≤d) :
    (∀ y : Guard.Word (dim q d),
      Hamiltonian (net (wrap cs q d) (dim q d)).vs
        ((net (wrap cs q d) (dim q d)).edges y)) ↔
    ∀ x : Guard.Word q, Accept cs x :=
  (uniform _ _).trans (forall_iff cs q hd)

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.raw_size
#print axioms LoopLock.Quant.Middle.exact_words
#print axioms LoopLock.Quant.Middle.growth
#print axioms LoopLock.Quant.Middle.graph_bound
#print axioms LoopLock.Quant.Middle.graph_match

