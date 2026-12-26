-- SPDX-License-Identifier: MIT
import MDBFixed
/-!
仅给原盘与新见证，逐步验证既达到曼哈顿下界又经过固定边。
已知解无需作为附加输入。方向串每步消耗两个二进制位。
-/
namespace MDBudget.Passage
open MDFlow.Boolean MDJoin MDVisit ClearRows Belt.Reversed
open MDFlow.Bip (Card transfer)
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5200

def accepts (n : Nat) (a : Array Nat) (b : Bool) (v : List (Bool × Bool)) : Bill Bool :=
  let g := Raster.accept n a none v
  let d := Bill.each (fun t => Bill.one (Test.symbol t)) v
  let u := scan (fromCell n b) (toward n) (n,n) d.val
  ⟨g.val && u.val,g.time+d.time+u.time+2⟩

theorem accepts_time (n : Nat) (a : Array Nat) (b : Bool) (v : List (Bool × Bool)) :
    (accepts n a b v).time≤16*a.size+12*v.length+22 := by
  have g := Raster.accept_time n a none v
  have d := Bill.each_uniform (fun t => Bill.one (Test.symbol t)) v 1 (fun _ _ => rfl)
  simp only [accepts,d,(scan_ok n _ _ _ _).2,Bill.each_val,List.length_map]
  omega

variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

theorem inside (b : Bool) :
    let n := side (box (Extra.add F))
    InBoard n (fromCell n b) ∧ InBoard n (toward n) ∧ Adj (fromCell n b) (toward n) := by
  have t := bonus_fit F
  cases b <;> simp only [InBoard,Adj,fromCell,toward,if_true,if_false,true_and,and_true] <;> omega

theorem criterion (b : Bool) (v : List (Bool × Bool)) :
    (accepts (side (box (Extra.add F))) (cells (Extra.add F)) b v).val=true ↔
      tagged F b (v.map Test.symbol) := by
  have s := (MDFlow.Parsimonious.law (Extra.add F)).minimum (Extra.forward F none trivial).1
  have k := prices (box (Extra.add F)) (ds:=v.map Test.symbol) s
  simp only [accepts,Bool.and_eq_true,Bill.each_val,Bill.one,tagged,k,uses]
  rw [Raster.accepted (solid (box (Extra.add F))) (packed (Extra.add F))]
  simp only [strict,Raster.wanted,Option.getD,List.length_map,M]

theorem counted {b : Bool} {k : Nat} (t : Card (tagged F b) k) :
    let G := Extra.add F
    Card (fun v => (accepts (side (box G)) (cells G) b v).val=true) k := by
  apply transfer t (List.map Test.bits) (List.map Test.symbol)
  · intro ds h
    rw [criterion,List.map_map]
    simpa [Function.comp_def,Test.bits_ok] using h
  intro v h
  rw [criterion] at h
  rw [List.map_map]
  simpa [Function.comp_def,Test.symbol_ok] using h

#print axioms accepts_time
#print axioms inside
#print axioms counted
end MDBudget.Passage
