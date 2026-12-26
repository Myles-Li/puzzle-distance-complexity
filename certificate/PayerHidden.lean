-- SPDX-License-Identifier: MIT
-- 大量互不相交的窗口可以分别省下一对未跟踪的竖步。所有模式共享逐牌逐轴预算。
import PayerVault
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {n b k L : Nat} {u : Normal n} {P : List (Number n)}
  {A : Fin k → XY → Prop}

def ApartWindows (A : Fin k → XY → Prop) :=
  ∀ i j x,A i x → A j x → i=j

def Doors (n k : Nat) (u : Normal n) :=
  ∃ A : Fin k → XY → Prop, ApartWindows A ∧ ∀ i,Vault n u (A i)

theorem empty_window (sep : ApartWindows A) (small : P.length<k) :
    ∃ i,Omitted n P (A i) := by
  apply Classical.byContradiction
  intro bad
  have hit (i : Fin k) : ∃ l,l∈P ∧ A i ((rowGoal n).1 l) := by
    apply Classical.byContradiction
    intro none
    exact bad ⟨i,fun l mem m => none ⟨l,mem,m⟩⟩
  obtain ⟨id,known⟩ := Classical.axiomOfChoice hit
  have inj : ∀ i j,id i=id j → i=j :=
    fun i j eq => sep i j _ (known i).2 (by rw [eq];exact (known j).2)
  obtain ⟨i,off⟩ := omitted inj small
  exact off (known i).1

theorem Doors.cover (h : Doors n k u) (small : b<k) :
    Covers project (rule n) b u (rowGoal n) (wallet n u (rowGoal n)) := by
  obtain ⟨A,sep,act⟩ := h
  intro P size _
  obtain ⟨i,miss⟩ := empty_window sep (Nat.lt_of_le_of_lt size small)
  exact (act i).pay miss

theorem Doors.weak (h : Doors n k u) (small : b<k) : Weak n b L u (fun _ => True) := by
  intro gs paid _
  have le := weighted_le (h.cover small) gs paid
  rw [wallet_size] at le
  exact le

-- 联合预算允许不同投影使用不同路径，账本则同时限制每个被跟踪数及每轴的匿名步数。
noncomputable def jointDB (n b : Nat) (u : Normal n) :=
  joint project (rule n) b (fun _ _ => 0) 1 u (rowGoal n)

theorem baseline (u : Normal n) {v : List (Full (Number n))}
    (act : Covers project (rule n) b u (rowGoal n) v) (pos : 1≤b) :
    score n u≤v.length := by
  have high := Nat.add_le_add (md_paid act pos (clean_labels _) true)
    (md_paid act pos (clean_labels _) false)
  rw [both_axes] at high
  rw [score,←wallet_size,wallet,length_cash]
  exact high

theorem Doors.equality (h : Doors n k u) (pos : 1≤b) (small : b<k) :
    jointDB n b u=score n u := by
  have act := h.cover small
  let f := Feasible project (rule n) b (fun _ _ => 0) 1 u (rowGoal n)
  have pay : f (score n u) :=
    ⟨_,wallet_size _ _ _,act,fun _ => Nat.zero_le _⟩
  have spec := minimum_spec (P:=f) ⟨_,pay⟩
  obtain ⟨v,len,cover,_⟩ := spec.1
  exact Nat.le_antisymm (spec.2 _ pay) (Nat.le_trans (baseline _ cover pos) (Nat.le_of_eq len))

theorem Doors.linear (h : Doors n k u) (pos : 2≤b) (small : b<k) (d : Bool) :
    OptimalSearch.Sliding.linear n d (labels n) u (rowGoal n)=
      total ((labels n).map (axis d u (rowGoal n))) := by
  have le := linear_paid (h.cover small) pos (clean_labels _) d
  rw [wallet,axis_cash] at le
  exact Nat.le_antisymm le (Nat.le_add_right _ _)

#print axioms empty_window
#print axioms Doors.cover
#print axioms Doors.weak
#print axioms Doors.equality
#print axioms Doors.linear

-- MARKER
end Geo.Axis
