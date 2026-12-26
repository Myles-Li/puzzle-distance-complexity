-- SPDX-License-Identifier: MIT
-- 一个入口覆盖原始输入、拒绝分支、完整数组、证书、接受分支数和生成费用。
import MDFNamedIssue
namespace MDBudget.Named
open MDFlow MDJoin PriorityBoard MDFlow.Bip
set_option maxHeartbeats 400000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

def verify (b : Bool) (p : Puzzle) :=
  if b then Raster.check p.n p.cells none p.steps
  else Raster.check p.n p.cells (some p.steps.length) p.steps

def witness (b : Bool) (p : Puzzle) (v : List (Bool × Bool)) :=
  if b then Raster.other p.n p.cells p.steps v else Raster.accept p.n p.cells none v

variable (s : Form) (b : Bool)

theorem outcome (h : Well s) :
    ∃ p,(issue s b).val=some p ∧ p.n=FromShort.span b s.names.length s.rows.length ∧
        p.cells.size=p.n*p.n ∧ (issue s b).time≤charge p.n ∧
        (verify b p).val=true ∧ Card (fun v => (witness b p v).val=true) (number s h) := by
  refine ⟨(certified s b h).val,(accepted s b h).1,sideSize s b h,?_,timed s b h,?_⟩
  · cases b
    · exact (FromShort.ordinary (source s h)).2.1
    exact (FromShort.alternate (source s h)).2.1
  rw [←same s h]
  cases b
  · exact (FromShort.ordinary (source s h)).2.2.2
  exact (FromShort.alternate (source s h)).2.2.2

theorem total :
    ((issue s b).val=none ↔ ¬Well s) ∧
    (∀ h : Well s,∃ p,(issue s b).val=some p ∧
      (verify b p).val=true ∧ Card (fun v => (witness b p v).val=true) (number s h)) := by
  refine ⟨⟨?_,fun h => (reject s b h).1⟩,?_⟩
  · intro e h
    rw [(accepted s b h).1] at e
    contradiction
  intro h
  obtain ⟨p,e,_,_,_,a,c⟩ := outcome s b h
  exact ⟨p,e,a,c⟩

#print axioms outcome
#print axioms total
end MDBudget.Named
