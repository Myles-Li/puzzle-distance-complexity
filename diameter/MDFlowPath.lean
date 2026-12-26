-- SPDX-License-Identifier: MIT
-- 层与层衔接的单位步证明，包括两端列相邻、横段长度为零的情形。
import MDCourse
namespace MDGrid
open MDScene Rail
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def Flow : Spot → List (Rail T C) → Spot → Prop
  | p,[],q => adj p q
  | p,a::l,q => adj p (entry N a) ∧ Flow (exit N a) l q

theorem sew {a : Rail T C} {p q : Spot} {l r : List (Rail T C)} :
    Flow N p (l ++ a::r) q ↔ Flow N p l (entry N a) ∧ Flow N (exit N a) r q := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    change (adj p (entry N b) ∧ Flow N (exit N b) (l ++ a::r) q) ↔
      (adj p (entry N b) ∧ Flow N (exit N b) l (entry N a)) ∧ _
    rw [ih,and_assoc]

def lip (e : Pin T C) (b : Bool) := (17*(col N e b:Int),(31:Int))

theorem descent (e : Pin T C) (n : Nat) (h : n ≤ row N e) :
    Flow N (lip N e true) (series false (Rail.v e true) n) (vEdge (col N e true) n false) := by
  induction n with
  | zero => simp [series,Flow,adj,vEdge,lip]
  | succ n ih =>
    have lt : n≠row N e := by omega
    change Flow N _ (series false (Rail.v e true) n ++ [.v e true n]) _
    apply (sew N).mpr
    have s := ih (by omega)
    simp only [entry,exit,lt,and_false,if_false,Flow]
    refine ⟨s,?_⟩
    simp [adj,vEdge] <;> omega

theorem ascent (e : Pin T C) (n : Nat) (h : n ≤ row N e) :
    Flow N (vEdge (col N e false) n false) (series true (Rail.v e false) n) (lip N e false) := by
  induction n with
  | zero => simp [series,Flow,adj,vEdge,lip]
  | succ n ih =>
    have lt : n ≠ row N e := by omega
    change Flow N _ (Rail.v e false n::series true (Rail.v e false) n) _
    simp only [Flow,entry,exit,lt,and_false,if_false]
    refine ⟨?_,ih (by omega)⟩
    simp [adj,vEdge] <;> omega

theorem east (e : Pin T C) (h : west N e=false) (n : Nat) :
    Flow N (hEdge (leftmost N e) (row N e) true) (series false (stripe N e) n)
      (hEdge (leftmost N e+n+1) (row N e) false) := by
  induction n with
  | zero => simp [series,Flow,adj,hEdge] <;> omega
  | succ n ih =>
    change Flow N _ (series false (stripe N e) n ++ [stripe N e n]) _
    apply (sew N).mpr
    simp only [entry,exit,stripe,h,Flow]
    refine ⟨ih,?_⟩
    simp [adj,hEdge] <;> omega

theorem goingWest (e : Pin T C) (h : west N e=true) (n : Nat) :
    Flow N (hEdge (leftmost N e+n+1) (row N e) false) (series true (stripe N e) n)
      (hEdge (leftmost N e) (row N e) true) := by
  induction n with
  | zero => simp [series,Flow,adj,hEdge] <;> omega
  | succ n ih =>
    change Flow N _ (stripe N e n::series true (stripe N e) n) _
    simp only [Flow,entry,exit,stripe,h]
    refine ⟨?_,ih⟩
    simp [adj,hEdge] <;> omega

theorem across (e : Pin T C) :
    Flow N (exit N (Rail.v e true (row N e))) (spine N e) (entry N (Rail.v e false (row N e))) := by
  have sides := left_edge N e
  simp only [entry,exit,and_self,if_true,spine]
  cases eq : west N e
  · rw [if_neg (by simp [eq])] at sides
    exact sides.1.symm ▸ sides.2.symm ▸ east N e eq (span N e)
  rw [if_pos eq] at sides
  exact sides.1.symm ▸ sides.2.symm ▸ goingWest N e eq (span N e)

theorem route (e : Pin T C) :
    Flow N (lip N e true) (course N e) (lip N e false) := by
  change Flow N _
    ((series false (Rail.v e true) (row N e) ++ [.v e true (row N e)]) ++
     (spine N e ++ .v e false (row N e) :: series true (Rail.v e false) (row N e))) _
  rw [List.append_assoc,List.cons_append,List.nil_append,sew,sew]
  exact ⟨descent N e _ (Nat.le_refl _),across N e,ascent N e _ (Nat.le_refl _)⟩

end MDGrid

