-- SPDX-License-Identifier: MIT
import MDBPoll
/-!
按首个正文字门的无向横边，逐一计算接受的最短解。
把四方向字一一转换为实际核验器的二位符号串。
-/
namespace MDBudget.Ballot
open MDFlow.Boolean MDFlow.Bip MDJoin MDVisit ClearRows Belt.Reversed
open MDBudget.PriorityBoard MDBudget.Match MDBudget.Passage
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 5500
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

def more :=
  ∃ s t, Card (shortest (box (form D))) s ∧ Card (selected D true) t ∧ s<2*t

theorem majority :
    more D ↔ 2^D.inputs.seq.length<2*D.number := by
  constructor
  · rintro ⟨s,t,a,b,c⟩
    rw [Card.unique a (shortest_count D h),Card.unique b (passing D h)] at c
    exact c
  exact fun e => ⟨_,_,shortest_count D h,passing D h,e⟩

theorem edge (b : Bool) :
    let n := side (box (form D))
    InBoard n (fromCell n b) ∧ InBoard n (toward n) ∧ Adj (fromCell n b) (toward n) := by
  have t := side_length D
  cases b <;> simp only [InBoard,Adj,fromCell,toward,if_true,if_false,true_and,and_true] <;> omega

theorem verifier (b : Bool) (v : List (Bool × Bool)) :
    (Passage.accepts (side (box (form D))) (cells (form D)) b v).val=true ↔
      selected D b (v.map Test.symbol) := by
  have k := prices (box (form D)) (ds:=v.map Test.symbol) (minimum D h)
  simp only [Passage.accepts,Bool.and_eq_true,Bill.each_val,Bill.one,selected,k,uses]
  rw [Raster.accepted (solid (box (form D))) (packed (form D))]
  simp only [strict,Raster.wanted,Option.getD,List.length_map,M]

theorem exact_count :
    Card (fun v => (Passage.accepts (side (box (form D))) (cells (form D)) true v).val=true)
      D.number := by
  apply transfer (passing D h) (List.map Test.bits) (List.map Test.symbol)
  · intro ds p
    rw [verifier D h,List.map_map]
    simpa [Function.comp_def,Test.bits_ok] using p
  intro v p
  rw [verifier D h] at p
  rw [List.map_map]
  simpa [Function.comp_def,Test.symbol_ok] using p

#print axioms majority
#print axioms edge
#print axioms exact_count
end MDBudget.Ballot
