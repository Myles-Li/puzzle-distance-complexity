-- SPDX-License-Identifier: MIT
-- 普通块 17 格，横穿交叉器 16 格，竖穿交叉器 20 格。保留有向渠道的单独记账。
import MDBranchCost
namespace MDGrid
open MDScene DirectedTRVB Rail
variable {A T C X : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem series_len (b : Bool) (f : Nat → A) (n : Nat) : (series b f n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> simp [series,ih]

def blockCost (e : Pin T C) := 2*row N e + 1 +
  ((col N e false - row N e) + (row N e - col N e false))

def blocks := mass (blockCost N) (pins N).seq

theorem course_len (e : Pin T C) : (course N e).length=blockCost N e := by
  have h := span_ne N e
  simp only [course,leg,spine,List.length_append,series_len,span,west,decide_eq_true_eq,blockCost,row]
  split <;> omega

def extra (b : Bool) (z : X × Bool) := if z.2=b then 2 else 0

theorem lay_count (a : Rail T C) :
    (lay N a).cells.length + mass (extra false) (lay N a).marks =
    17 + (lay N a).marks.length + mass (extra true) (lay N a).marks := by
  unfold lay
  cases MDGrid.lookup N (atBlock N a) with
  | none =>
    change (install (fixing N a) (plain N a)).cells.length + 0 = 17 + 0 + 0
    rw [installed,List.length_map]
    cases a with
    | h => rfl
    | v e b j =>
      change (Patch.simple b (decide (j = row N e))).cells.length + 0 = 17 + 0 + 0
      cases b <;> cases decide (j = row N e) <;> rfl
  | some x =>
    change (splice (crossMount N x) x a.vertical).cells.length + _ = _
    rw [splice_cells,List.length_map]
    cases a <;> rfl

theorem strip_count (l : List (Rail T C)) :
    let ms := gather (fun a => (lay N a).marks) l
    (gather (fun a => (lay N a).cells) l).length + mass (extra false) ms =
      17*l.length + ms.length + mass (extra true) ms := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq := lay_count N a
    simp only [gather,List.length_append,List.length_cons,mass.join] at ih ⊢
    omega

theorem cable_count (e : Pin T C) :
    (cable N e).cells.length + mass (extra false) (cable N e).marks =
    17*blockCost N e + endsCost N e + (cable N e).marks.length +
      mass (extra true) (cable N e).marks := by
  have h := strip_count N (course N e)
  rw [course_len] at h
  rw [cable_cells]
  simp only [cable,Rope.join_marks,path_marks,Rope.marks,List.append_nil,List.nil_append,
    List.length_append,List.length_reverse,endsCost,strip]
  omega

end MDGrid
#print axioms MDGrid.cable_count
