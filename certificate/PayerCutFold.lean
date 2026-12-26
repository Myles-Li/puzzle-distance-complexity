-- SPDX-License-Identifier: MIT
-- 过界步全部压成零。折叠到上方半平面时，行 e+1 作一次过渡，列差至多一。
-- 这种映射是否存在取决于区域几何，不能由封闭性直接推出。
import PayerCutValue
open ClearRows
namespace Geo.Cut
open Comb
set_option maxHeartbeats 1800000

def paint (n k h : Nat) : Mask :=
  fun v => by
    let p := zone k h (localAt n v)
    let inst : Decidable p := by dsimp only [p,zone];infer_instance
    exact decide p

variable {n k h : Nat} {e : Int} {u v w : XY}

theorem painted : paint n k h u=true ↔ region n k h u := by
  simp [paint,region]

theorem unpainted : paint n k h u=false ↔ ¬region n k h u := by
  simp [paint,region]

def offset (e : Int) (k : Nat) (r c : Int) :=
  if r≤e then 0 else if c≤1 then (1:Int) else if c≤6 then 0
  else if c≤4*(k:Int)+7 ∨ r≤e+1 then -1 else -2

def foldMap (e : Int) (k : Nat) (v : XY) : XY :=
  (min e v.1,v.2+offset e k v.1 v.2)

theorem fixed (up : u.1≤e) (k : Nat) : foldMap e k u=u := by
  apply Prod.ext
  · simp [foldMap,Int.min_def]
    omega
  simp [foldMap,offset,up]

theorem nearby (near : Adj u v) (e : Int) (k : Nat) :
    md (foldMap e k u) (foldMap e k v)≤1 := by
  unfold Adj at near
  simp only [md,foldMap,offset,Int.min_def]
  repeat' first | omega | split

theorem lower (room : Room n k h e) (on : region n k h u) :
    e+2≤u.1 ∧ 2≤u.2 ∧ u.2≤4*(k:Int)+7 := by
  have high := room.high
  simp only [region,zone,localAt] at on
  omega

theorem collapse (room : Room n k h e) (near : Adj u v)
    (on : region n k h u) (off : ¬region n k h v) : foldMap e k u=foldMap e k v := by
  obtain ⟨depth,_,_⟩ := lower room on
  unfold Adj at near
  have mv : e≤v.1 := by omega
  have mu : e≤u.1 := by omega
  apply Prod.ext
  · simp [foldMap,Int.min_def,mu,mv]
  simp only [region,zone,localAt] at on off
  simp only [foldMap,offset]
  repeat' first | omega | split

theorem stable_fold (room : Room n k h e) (w : XY) :
    Stable (paint n k h) (fun v => md (foldMap e k v) w) := by
  intro u v near
  dsimp only
  by_cases same : paint n k h u=paint n k h v
  · rw [if_pos same]
    have := nearby near e k
    unfold md at *
    omega
  have zero : foldMap e k u=foldMap e k v := by
    cases hu : paint n k h u <;> cases hv : paint n k h v <;> simp [hu,hv] at same
    · have rev : Adj v u := by unfold Adj at *;omega
      exact (collapse room rev (painted.mp hv) (unpainted.mp hu)).symm
    exact collapse room near (painted.mp hu) (unpainted.mp hv)
  rw [zero]
  exact Nat.le_add_right _ _

theorem works_high (room : Room n k h e) (a : u.1≤e) (b : v.1≤e) :
    Works (paint n k h) u v := by
  refine ⟨_,stable_fold room u,?_⟩
  simp [fixed a,fixed b,md]

#print axioms nearby
#print axioms collapse
#print axioms works_high
end Geo.Cut
