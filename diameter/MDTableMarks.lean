-- SPDX-License-Identifier: MIT
-- 证明双重扫描得到与规格完全相同的交叉器序列，包括先后顺序。
import MDTableArcs
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {A B : Type} {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem good_join (P : A → Prop) [DecidablePred P] (l r : List A) :
    takeGood P (l++r)=takeGood P l ++ takeGood P r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,takeGood,takeGood,ih]
    split <;> rfl

abbrev signed (ys : List (Pin T C)) := gather (fun y => [(y,false),(y,true)]) ys

def certified (l : List (Key T C)) :=
  (takeGood (hits N) l).map (mark N)

theorem cert_join (l r : List (Key T C)) :
    certified N (l++r)=certified N l ++ certified N r := by
  rw [certified,good_join,List.map_append]; rfl

theorem check_spec (x y : Pin T C) (s : Bool) :
    check N (arc N x) (arc N y) s = certified N [(x,y,s)] := by
  rw [check,certified,takeGood]
  have h : collide N (arc N x) (arc N y) s ↔ hits N (x,y,s) :=
    collides N _ _ _
  split <;> split
  · rename_i t p
    exact congrArg (List.cons · []) (Mark.eq N _)
  · rename_i t p
    exact False.elim (p (h.mp t))
  · rename_i t p
    exact False.elim (t (h.mpr p))
  rfl

theorem row_spec (x : Pin T C) (ys : List (Pin T C)) :
    gather (tests N (arc N x)) (ys.map (arc N)) =
    certified N ((signed ys).map (Prod.mk x)) := by
  induction ys with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,gather,ih,tests,check_spec,check_spec,← cert_join,← cert_join]
    rfl

theorem grid_spec (xs ys : List (Pin T C)) :
    gather (fun x => gather (tests N x) (ys.map (arc N))) (xs.map (arc N)) =
    certified N (gather (fun x => (signed ys).map (Prod.mk x)) xs) := by
  induction xs with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,gather,gather,row_spec,ih,← cert_join]

theorem marks_spec :
    (allMarks N (headers N).val).val=(crossings N).seq.map (mark N) := by
  rw [header_list]
  exact grid_spec N _ _

theorem mark_ports :
    (allMarks N (headers N).val).val.map Mark.port=(crossings N).seq := by
  rw [marks_spec,List.map_map]
  exact List.map_id _

end MDGrid.Tables
