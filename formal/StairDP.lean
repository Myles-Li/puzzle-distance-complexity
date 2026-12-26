-- SPDX-License-Identifier: MIT
-- 每个固定正整数 h 上，判定 d=M+2h 同时要求一个公式可满足、另一个不可满足。
import StairBatch
import StairLogic
namespace MDFlow.Input
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1550000
variable {k : Nat}

theorem Batch.read (B : Batch k) (d : Nat) (q : B.optimal d) :
    d=B.M+2*B.errors :=
  Nat.le_antisymm (q.2 _ B.result.best.1) (B.result.best.2 _ q.1)

theorem Batch.iffof (B : Batch k) (h : Nat) :
    B.optimal (B.M+2*h) ↔ B.errors=h := by
  constructor
  · intro q
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      (Nat.add_left_cancel (B.read _ q).symm)
  intro e
  rw [←e]
  exact B.result.best

theorem Batch.value (B : Batch k) (d : Nat) (q : B.optimal d) :
    (d-B.M)/2=B.errors := by
  rw [B.read _ q,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

namespace Pair
def questions (t : Nat) (f g : Raw) (i : Fin (t+2)) : Raw :=
  if i.val=0 then f else if i.val=1 then both f g else [[]]

variable (t : Nat) (f g : Raw) (a : Three f) (b : Three g)

def instanceOf (a : Three f) (b : Three g) : Batch (t+2) where
  forms := questions t f g
  cap := f.length+g.length+1
  pos := by omega
  three i := by
    unfold questions
    split
    · exact a
    split
    · exact both_three a b
    simp [Three]
  bounded i := by
    unfold questions
    split
    · omega
    split
    · rw [both_len]; omega
    simp

theorem first_cost (c : Fin (k+1) → Bool) :
    MDStair.cost c=(if c ⟨0,by omega⟩ then 1 else 0)+MDStair.cost (fun i => c i.succ) := by
  simp only [MDStair.cost,tally,Belt.indices,List.map_cons,List.map_map,total,Function.comp_def]

theorem all_bad (t) : MDStair.cost (k:=t) (fun _ => true)=t := by
  rw [MDStair.cost,tally_all,size_indices]

theorem count (a : Three f) (b : Three g) :
    (instanceOf t f g a b).errors=
      (if lost f then 1 else 0)+((if lost (both f g) then 1 else 0)+t) := by
  let c := fun i => lost (questions t f g i)
  change MDStair.cost c=_
  rw [first_cost c,first_cost (fun i => c i.succ)]
  have all : (fun i : Fin t => c i.succ.succ)=(fun _ => true) := by
    funext i
    apply lost_true.mpr
    rw [questions,if_neg (by simp),if_neg (by simp)]
    exact no_sat
  rw [all,all_bad]
  simp [c,questions]

theorem fixed (a : Three f) (b : Three g) :
    let B := instanceOf t f g a b
    B.optimal (B.M+2*(t+1)) ↔ Sat f ∧ ¬Sat g := by
  dsimp only
  rw [Batch.iffof,count]
  by_cases x : Sat f
  · rw [lost_false.mpr x]
    by_cases y : Sat g
    · rw [lost_false.mpr (both_sat.mpr ⟨x,y⟩)]
      simp [x,y]; omega
    have u := lost_true.mpr (show ¬Sat (both f g) from fun s => y (both_sat.mp s).2)
    rw [u]
    simp [x,y,Nat.add_comm]
  have u := lost_true.mpr (show ¬Sat (both f g) from fun s => x (both_sat.mp s).1)
  rw [u,lost_true.mpr x]
  simp [x]
  omega
end Pair
end MDFlow.Input
#print axioms MDFlow.Input.Pair.fixed

