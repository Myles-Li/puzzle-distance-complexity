-- SPDX-License-Identifier: MIT
import MDBReadBack
/-!
一次方向扫描即可给出原始按序输入名和值。对指定版本，区分指定串和其余串。
费用含初始化、询问输入表长度和输出所有输入值。
-/
namespace MDBudget.Marker
open MDFlow.Boolean MDJoin DirectedTRVB
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 5000
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

theorem strict_inverse (ds : List Arrow.Dir) (p : strict (box D.triple) ds) :
    let z := decode (side (box D.triple)) D.inputs.seq false ds
    z.time=2*ds.length+5*D.inputs.seq.length+11 ∧
    ∃ x,D.accepts x=true ∧ z.val=some (records D.inputs.seq x) ∧ emit D.triple (D.eval x)=ds := by
  have t := (circuit_inverse D h).2 ds p
  exact ⟨decode_time _ _ _ _,_,t.1,basic D ds,t.2⟩

theorem designated (F : MDFlow.Triple I J) [DecidableEq J] :
    original F (known F)=none := by
  have v := Extra.forward F none trivial
  have t := direct (Extra.add F) _ v.1
  rw [original,known,t.2,v.2]

theorem shortest_inverse (ds : List Arrow.Dir)
    (p : shortest (box (Extra.add D.triple)) ds) :
    let z := decode (side (box (Extra.add D.triple))) D.inputs.seq true ds
    z.time=2*ds.length+5*D.inputs.seq.length+11 ∧
    (z.val=none ↔ ds=known D.triple) ∧
    (ds≠known D.triple →
      ∃ x,D.accepts x=true ∧ z.val=some (records D.inputs.seq x) ∧ more D.triple (D.eval x)=ds) := by
  dsimp only
  rw [decode_time,extra]
  by_cases d : ds=known D.triple
  · rw [d,designated]
    exact ⟨rfl,iff_of_true rfl rfl,fun e => False.elim (e rfl)⟩
  obtain ⟨x,w,e,l⟩ := (circuit_alternates D h).2 ds p d
  rw [e]
  exact ⟨rfl,iff_of_false (by intro i;cases i) d,fun _ => ⟨x,w,rfl,l⟩⟩

#print axioms strict_inverse
#print axioms shortest_inverse
end MDBudget.Marker
