-- SPDX-License-Identifier: MIT
-- 短句补齐时多一个固定真位。读取方向串时略过该位，无须提供公式或生成盘。
import MDFShortCost
import MDBRestore
namespace MDBudget.FromShort
open MDFlow.Short MDJoin DirectedTRVB Marker MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5500
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : CNF I J)

def readBits (n : Nat) (xs : List I) (extra : Bool) (ds : List Arrow.Dir) :
    Bill (Option (List (I × Bool))) :=
  let a := Probe.decode n (2*xs.length+7) ds
  let b := collect a.val (if extra then 2 else 1) xs
  ⟨if extra && value a.val 0 then none else some b.val,a.time+b.time+xs.length+3⟩

theorem readTime (n : Nat) (xs : List I) (b : Bool) (ds : List Arrow.Dir) :
    (readBits n xs b ds).time=2*ds.length+5*xs.length+13 := by
  simp only [readBits,(Probe.decode_ok _ _ _).1,timing]
  omega

theorem place (i : I) : pos (some i) F.triple.atoms.seq=pos i F.atoms.seq+1 := by
  change pos (some i) (none::F.atoms.seq.map some)=_
  rw [pos,if_neg (by simp),some_pos _ _ (F.atoms.every i)]

theorem originalBits (ds : List Arrow.Dir) :
    let N := box F.triple
    (readBits (side N) F.atoms.seq false ds).val=some (records F.atoms.seq (undo F ds)) := by
  let k := 2*F.atoms.seq.length+7
  let a := (Probe.decode (side (box F.triple)) k ds).val
  have e (i : I) (_ : i∈F.atoms.seq) : value a (1+pos i F.atoms.seq)=undo F ds i := by
    have t := MDGrid.index_lt F.atoms i
    rw [Nat.add_comm 1,←place F]
    apply slot F.triple ds (some i) k
    rw [place]
    omega
  exact congrArg some (recover a 1 F.atoms.seq _ F.atoms.clean e)

theorem moreBits (ds : List Arrow.Dir) :
    let N := box (Extra.add F.triple)
    (readBits (side N) F.atoms.seq true ds).val=
      Option.map (records F.atoms.seq) (extract F ds) := by
  let k := 2*F.atoms.seq.length+7
  let a := (Probe.decode (side (box (Extra.add F.triple))) k ds).val
  let f := restore (Extra.add F.triple) ds
  have e (i : I) (_ : i∈F.atoms.seq) :
      value a (2+pos i F.atoms.seq)=MDFlow.Short.read (Extra.base f) i := by
    have t := MDGrid.index_lt F.atoms i
    rw [show 2+pos i F.atoms.seq=pos i F.atoms.seq+1+1 by omega,←place F,←shifted F.triple]
    apply slot (Extra.add F.triple) ds (Extra.x (some i)) k
    rw [shifted,place]
    omega
  have u := recover a 2 F.atoms.seq _ F.atoms.clean e
  have lead : value a 0=f none := by
    rw [←initial F.triple]
    apply slot (Extra.add F.triple) ds none k
    rw [initial]
    omega
  change (if true && value a 0 then none else some (collect a 2 F.atoms.seq).val)=
    Option.map (records F.atoms.seq) (Option.map MDFlow.Short.read (Extra.decode f))
  rw [lead,u,Extra.decode]
  cases f none <;> rfl

theorem strict_read (ds : List Arrow.Dir) (p : strict (box F.triple) ds) :
    let z := readBits (side (box F.triple)) F.atoms.seq false ds
    z.time=2*ds.length+5*F.atoms.seq.length+13 ∧
    ∃ x,F.Satisfied x ∧ z.val=some (records F.atoms.seq x) ∧ run F x=ds := by
  have t := (inverse F).2 ds p
  exact ⟨readTime _ _ _ _,_,t.1,originalBits F ds,t.2⟩

theorem shortest_read (ds : List Arrow.Dir)
    (p : shortest (box (Extra.add F.triple)) ds) :
    let z := readBits (side (box (Extra.add F.triple))) F.atoms.seq true ds
    z.time=2*ds.length+5*F.atoms.seq.length+13 ∧
    (z.val=none ↔ ds=known F.triple) ∧
    (ds≠known F.triple →
      ∃ x,F.Satisfied x ∧ z.val=some (records F.atoms.seq x) ∧ more F x=ds) := by
  dsimp only
  rw [readTime,moreBits]
  by_cases d : ds=known F.triple
  · rw [d,extract,designated]
    exact ⟨rfl,iff_of_true rfl rfl,fun e => False.elim (e rfl)⟩
  obtain ⟨x,w,e,l⟩ := (other F).2 ds p d
  rw [e]
  exact ⟨rfl,iff_of_false (by intro i;cases i) d,fun _ => ⟨x,w,rfl,l⟩⟩


-- 自变量只剩可见盘边长，覆盖建表、两种证书以及整张按行排列的数字数组。
theorem measured (b : Bool) :
    let z := showGrid b (encode F) (valid F)
    z.time≤905*((z.val.n*z.val.n+1)*(z.val.n*z.val.n+1))+3*(z.val.n*z.val.n) := by
  have n : (showGrid b (encode F) (valid F)).val.n=
      span b F.atoms.seq.length F.clauses.seq.length := by
    cases b
    · exact (ordinary F).1
    exact (alternate F).1
  dsimp only
  rw [n]
  exact Nat.le_trans (display F b).2 (bill_bound b _ _)

#print axioms measured
#print axioms strict_read
#print axioms shortest_read
end MDBudget.FromShort
