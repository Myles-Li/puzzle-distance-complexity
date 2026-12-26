-- SPDX-License-Identifier: MIT
-- 正向见证程序。只向用户要求一张按声明列出的满足赋值，不要求提供扩展变量。
import MDFMoreSolve
namespace MDBudget.Named
open MDFlow.Short MDJoin PriorityBoard Match
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

abbrev Code := List (Bool × Bool)

def send (s : Form) (b : Bool) (ys : Labels) : Bill (Option Code) :=
  let u := valid s
  if h : u.val=true then
    let v := solve s ((valid_ok s).1.mp h) b ys
    let w := Input.mapB Test.bits v.val
    ⟨some w.val,u.time+v.time+w.time+2⟩
  else ⟨none,u.time+1⟩

variable (s : Form) (h : Well s) (b : Bool)
theorem sent (x : Name s → Bool) (p : Satisfies s x) :
    let z := send s b (answer s x)
    let ds := word (source s h) b x
    z.val=some (binary ds) ∧
    z.time≤budget s.names.length s.rows.length+writingCost b s.names.length s.rows.length+
      2*ds.length+3 := by
  have u := (valid_ok s).2
  have t := solves s h b x p
  dsimp only [send]
  rw [dif_pos ((valid_ok s).1.mpr h)]
  dsimp only
  rw [(Input.map_ok _ _).1,(Input.map_ok _ _).2,t.1]
  exact ⟨rfl,by dsimp only at t;omega⟩

theorem bounded {I J : Type} [DecidableEq I] [DecidableEq J] (f : CNF I J)
    (x : I → Bool) (v : f.Satisfied x) :
    let n := FromShort.span b f.atoms.seq.length f.clauses.seq.length
    32*(word f b x).length≤n*n := by
  cases b
  · have m := ((FromShort.inverse f).1 x v).1.2
    have e : side (box f.triple)=FromShort.span false f.atoms.seq.length f.clauses.seq.length :=
      (FromShort.dimensions f).1
    dsimp only
    rw [word,if_neg (by decide : false≠true),m,←e]
    exact (area f.triple).1
  have g := bonus_count f.triple
  have k : strict (box (Extra.add f.triple)) (known f.triple) := ⟨g.1.1,g.2.1⟩
  have m := ((prices _ (path _ k)).mp ((FromShort.other f).1 x v).1.1).2
  have e : side (box (Extra.add f.triple))=
      FromShort.span true f.atoms.seq.length f.clauses.seq.length :=
    (FromShort.dimensions f).2
  dsimp only
  rw [word,if_pos rfl,m,←e]
  exact (area (Extra.add f.triple)).1

#print axioms sent
#print axioms bounded
end MDBudget.Named
