-- SPDX-License-Identifier: MIT
import MDBRead
/-!
电路输入依次排在所有门输出之前。指定盘额外占用第一个变量。
解码器无须输入电路、公式、模式键值表或完整盘面。
-/
namespace MDBudget.Marker
open MDFlow.Boolean MDJoin DirectedTRVB
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 5000
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q)

theorem input_pos (i : I) :
    pos (Sum.inl i : Signal I q) D.triple.atoms.seq=pos i D.inputs.seq :=
  prefix_slot i _ (MDFlow.finite q).seq (D.inputs.every i)

theorem basic (ds : List Arrow.Dir) :
    let N := box D.triple
    (decode (side N) D.inputs.seq false ds).val=
      some (records D.inputs.seq (Circuit.read (restore D.triple ds))) := by
  let k := 2*D.inputs.seq.length+5
  let a := (Probe.decode (side (box D.triple)) k ds).val
  have e (i : I) (_ : i∈D.inputs.seq) :
      value a (0+pos i D.inputs.seq)=Circuit.read (restore D.triple ds) i := by
    have t := MDGrid.index_lt D.inputs i
    rw [Nat.zero_add,←input_pos D]
    apply slot D.triple ds (.inl i) k
    rw [input_pos]
    omega
  exact congrArg some (recover a 0 D.inputs.seq _ D.inputs.clean e)

theorem extra (ds : List Arrow.Dir) :
    let N := box (Extra.add D.triple)
    (decode (side N) D.inputs.seq true ds).val=
      Option.map (records D.inputs.seq) (Option.map Circuit.read (original D.triple ds)) := by
  let k := 2*D.inputs.seq.length+5
  let a := (Probe.decode (side (box (Extra.add D.triple))) k ds).val
  let f := restore (Extra.add D.triple) ds
  have e (i : I) (_ : i∈D.inputs.seq) :
      value a (1+pos i D.inputs.seq)=Circuit.read (Extra.base f) i := by
    have t := MDGrid.index_lt D.inputs i
    rw [Nat.add_comm 1,←input_pos D,←shifted D.triple]
    apply slot (Extra.add D.triple) ds (Extra.x (.inl i)) k
    rw [shifted,input_pos]
    omega
  have t := recover a 1 D.inputs.seq _ D.inputs.clean e
  have lead : value a 0=f none := by
    rw [←initial D.triple]
    apply slot (Extra.add D.triple) ds none k
    rw [initial]
    omega
  change (if true && value a 0 then none else some (collect a 1 D.inputs.seq).val)=
    Option.map (records D.inputs.seq) (Option.map Circuit.read (Extra.decode f))
  rw [lead,t,Extra.decode]
  cases f none <;> rfl

#print axioms basic
#print axioms extra
end MDBudget.Marker
