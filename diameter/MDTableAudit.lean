-- SPDX-License-Identifier: MIT
-- 用实际记录数量审查各原线的固定预算。长表不按一个记录收费。
import MDGridBudget
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
set_option maxHeartbeats 1800000

theorem head_cap (e : Pin T C) (b : Bool) :
    (branch N e b).length ≤ 76 := by
  rw [lead_len]
  rcases e with _ | (⟨t,u⟩|t|⟨c,u⟩)
  · cases b <;> rw [root_x] <;>
      simp [nose,MDGrid.owner,mount,localPort,MDVisit.Mount.atCell,MDVisit.md] <;> decide
  · rw [tap_x]
    cases u <;> cases b <;> by_cases h : t=N.guard <;>
      simp [nose,MDGrid.owner,mount,localPort,MDVisit.Mount.atCell,MDVisit.md,h] <;> omega
  · rw [back_x]
    cases b <;> simp [nose,MDGrid.owner,mount,localPort,MDVisit.Mount.atCell,MDVisit.md] <;> omega
  rw [clock_x]
  cases u <;> cases b <;>
    simp [nose,MDGrid.owner,mount,localPort,MDVisit.Mount.atCell,MDVisit.md] <;> omega

theorem block_cap (a : Rail T C) :
    (Rail.lay N a).cells.length ≤ 20 ∧ (Rail.lay N a).marks.length ≤ 1 := by
  unfold Rail.lay
  cases MDGrid.lookup N (Rail.atBlock N a) with
  | none =>
    refine ⟨?_,Nat.zero_le _⟩
    rw [Rope.cells,installed,List.length_map]
    cases a with
    | h => exact (by decide : Patch.horiz.cells.length ≤ 20)
    | v e b j =>
      change (Patch.simple b (decide (j = row N e))).cells.length ≤ 20
      cases b <;> cases decide (j = row N e) <;> decide
  | some x =>
    refine ⟨?_,Nat.le_refl _⟩
    change (splice (crossMount N x) x a.vertical).cells.length ≤ 20
    rw [splice_cells,List.length_map]
    cases a.vertical <;> decide

theorem list_cap {A B : Type} (f : A → List B) (l : List A) (k : Nat)
    (s : ∀ a, (f a).length≤k) : (gather f l).length≤k*l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [gather,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ k]
    exact Nat.add_le_add (s a) ih

theorem wire_cap (e : Pin T C) :
    (course N e).length ≤ 3*width N ∧
    (strip N e).length ≤ 20*(course N e).length ∧
    (cable N e).marks.length ≤ (course N e).length := by
  refine ⟨?_,list_cap _ _ _ (fun a => (block_cap N a).1),?_⟩
  · have t := row_lt N e
    have h := col_lt N e false
    rw [course_len,blockCost]
    omega
  rw [cable,Rope.join_marks,path_marks]
  simp only [Rope.marks,List.append_nil,List.nil_append]
  have h := list_cap (fun a => (Rail.lay N a).marks) (course N e) 1
    (fun a => (block_cap N a).2)
  rw [Nat.one_mul] at h
  exact h

/-- 计入原门编号完整扫描、两头引线、按块查址与拼接、逐格写入、
    逐标记生成 via 和逐段生成 legs 的记录预算。 -/
def line_events (e : Pin T C) :=
    256*(N.taps.seq.length+N.clocks.seq.length+1) +
    8*((branch N e true).length+(branch N (N.wire e) false).length) +
    128*(course N e).length + 16*(strip N e).length +
    8*(cable N e).marks.length + 8*(ideal N e).line.length + 16

theorem line_cap (e : Pin T C) :
    line_events N e ≤ 1024*(3*width N+(pins N).seq.length+2) := by
  have a := head_cap N e true
  have b := head_cap N (N.wire e) false
  have c := wire_cap N e
  simp only [line_events,ideal,origins,Rope.starts,List.length_map,List.length_cons,pins_len]
  omega

end MDGrid.Tables
#print axioms MDGrid.Tables.line_cap
