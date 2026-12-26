-- SPDX-License-Identifier: MIT
-- 投影原始 Plan 的操作账。每次 tie 或 cross 按进入该操作的待办项数计一扫描。
-- 仅用于证明材料化表格的开销，不把交换证明本身视为一个机器指令。
import RibbonThin
namespace ArcNet.Plan
open Wire Marked
variable {A B : Type} {g : Network A} {l : List (Pair A)}
    {f : Network B} {r : List (Pair B)} {φ : A → B}

def Tight {B : Type} {f : Network B} {r : List (Pair B)} {φ : A → B}
    (p : Plan g l f r φ) : Prop :=
  match p with
  | .start => True
  | .reorder (r := old) step _ => Tight step ∧ old.length = r.length
  | @Plan.tie _ _ _ _T _eq _F _p old _s _φ0 step _ => Tight step ∧ old.length = r.length
  | .cross step => Tight step

def scans {B : Type} {f : Network B} {r : List (Pair B)} {φ : A → B}
    (p : Plan g l f r φ) : Nat :=
  match p with
  | .start => 0
  | .reorder step _ => scans step
  | @Plan.tie _ _ _ _T _eq _F _p old _s _φ0 step _ => scans step + (old.length+1)
  | .cross (r := old) step => scans step + (old.length+1)

theorem five_len {T : Type} (x : Pair (Site T)) (u : List (Pair (Site T))) :
    (Fork.vertical x u).length = 5 + u.length := by
  rw [Ribbon.Box.front,List.length_append,List.length_append,Ribbon.Box.north_len,
    Ribbon.Box.south_len,Ribbon.Box.carry_len]

theorem cardinal (p : Plan g l f r φ) (h : p.Tight) :
    r.length+p.ties=l.length+4*p.columns := by
  induction p with
  | start => simp [ties,columns]
  | reorder _ _ ih =>
    obtain ⟨q,s⟩ := h
    have y := ih q
    simp only [ties,columns]
    omega
  | tie _ _ ih =>
    obtain ⟨q,s⟩ := h
    have y := ih q
    simp only [List.length_cons,ties,columns] at y ⊢
    omega
  | cross _ ih =>
    have y := ih h
    simp only [List.length_cons,ties,columns,five_len] at y ⊢
    omega

theorem scans_le (p : Plan g l f r φ) (h : p.Tight) :
    p.scans ≤ (p.ties+p.columns)*(l.length+4*p.columns) := by
  induction p with
  | start => exact Nat.zero_le _
  | reorder _ _ ih => exact ih h.1
  | tie prev _ ih =>
    have z := prev.cardinal h.1
    have y := ih h.1
    simp only [List.length_cons] at z
    simp only [scans,ties,columns]
    rw [Nat.add_right_comm prev.ties 1 prev.columns,Nat.succ_mul]
    omega
  | cross prev ih =>
    have z := prev.cardinal h
    have y := ih h
    simp only [List.length_cons] at z
    have w := Nat.le_trans y (Nat.mul_le_mul_left _ (show l.length+4*prev.columns ≤
      l.length+4*(prev.columns+1) by omega))
    simp only [scans,ties,columns]
    rw [←Nat.add_assoc prev.ties prev.columns 1,Nat.succ_mul]
    omega

end ArcNet.Plan

