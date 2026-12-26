-- SPDX-License-Identifier: MIT
-- 给定非空公式簇，直接写出整盘的 M+2k 步保底解。
import StairWord
import StairBatch
namespace MDFlow.Input.Batch
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 2400000
set_option maxRecDepth 4200
variable {k : Nat} (B : Batch k)

def fallback (i : Fin k) : List Pos :=
  steps (B.size i) (Sharp.supplied (B.forms i))

def supplied : List Pos :=
  (make B.size B.step B.pos B.pos_size B.far).emit B.fallback (Belt.indices k)

theorem fallback_ok (i : Fin k) :
    Track (B.group i) (B.fallback i) (rowGoal (B.size i)) :=
  @track_steps (B.size i) (B.group i) (rowGoal (B.size i))
    (Sharp.supplied (B.forms i)) (Sharp.supplied_ok (B.forms i)).1

theorem fallback_len (i : Fin k) :
    (B.fallback i).length=Geo.score (B.size i) (B.group i)+2 :=
  (List.length_map (as:=Sharp.supplied (B.forms i))
    (f:=fun e : MDVisit.Cell × MDVisit.Cell => MDJoin.turn (B.size i) e.2)).trans
      (Sharp.supplied_ok (B.forms i)).2

theorem supplied_ok :
    Track B.board B.supplied (rowGoal B.side) ∧ B.supplied.length=B.M+2*k :=
  @MDStair.Ring.supplied k B.side k B.size B.group B.fallback
    (make B.size B.step B.pos B.pos_size B.far) B.legal B.fallback_ok B.fallback_len

#print axioms supplied_ok
end MDFlow.Input.Batch
