-- SPDX-License-Identifier: MIT
-- 副圈沿每带的两条水平边走，带间在第 3 列下接，最左第 1 列闭合。
import PayerField
open ClearRows
namespace Geo.Comb
set_option maxHeartbeats 1200000
variable {k h j i : Nat} {p : XY}

def bluePoint (k j i : Nat) : XY :=
  if i<4*k+4 then ((i:Int)+3,8*(j:Int)+3)
  else if i<4*k+6 then (4*(k:Int)+6,8*(j:Int)+i-4*k)
  else (8*(k:Int)+12-i,8*(j:Int)+6)

def blueStrip (k j : Nat) : Arc (3,8*(j:Int)+3) (3,8*(j:Int)+6) where
  count := 8*k+10
  point := bluePoint k j
  positive := by omega
  start := by simp [bluePoint]
  stop := by
    unfold bluePoint
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [Prod.mk.injEq,and_true]
    omega
  simple := by
    intro i t _ _ eq
    unfold bluePoint at eq
    repeat' first | split at eq | (simp only [Prod.mk.injEq,and_true,true_and] at eq;omega)
  link := by
    intro i _
    unfold bluePoint
    repeat' first | split | (simp only [Adj,true_and,and_true] <;> omega)

theorem blueStrip_step (hi : i<k) : (blueStrip k j).Step (hit j i) (east j i) := by
  refine ⟨4*i+5,by simp only [blueStrip];omega,?_,?_⟩
  all_goals
    simp only [blueStrip]
    rw [bluePoint,if_pos (by omega)]
    simp only [hit,east,Prod.mk.injEq,and_true]
    omega

theorem blueStrip_mem (mem : (blueStrip k j).Has p) :
    3≤p.1 ∧ p.1≤4*(k:Int)+6 ∧ 8*(j:Int)+3≤p.2 ∧ p.2≤8*(j:Int)+6 ∧
      (p.1<4*(k:Int)+6 → p.2%8=3 ∨ p.2%8=6) := by
  obtain ⟨i,hi,rfl⟩ := mem
  simp only [blueStrip,bluePoint] at hi ⊢
  repeat' first | split | (simp only [imp_true_iff,true_and,and_true] <;> omega)

theorem blue_body (k h : Nat) :
    ∃ a : Arc (3,3) (3,8*(h:Int)+6),
      (∀ v, a.Has v → 3≤v.1 ∧ blue k h v) ∧
      ∀ j, j≤h → ∀ i, i<k → a.Step (hit j i) (east j i) := by
  induction h with
  | zero =>
    refine ⟨blueStrip k 0,?_,?_⟩
    · intro v hv
      have := blueStrip_mem hv
      unfold blue
      omega
    intro j hj i hi
    have eq : j=0 := by omega
    subst j
    exact blueStrip_step hi
  | succ h ih =>
    obtain ⟨a,shape,steps⟩ := ih
    let bridge := Arc.vert (8*(h:Int)+7) (8*(h:Int)+10) 3
    let band := blueStrip k (h+1)
    have off : a.Apart bridge := by
      intro v hv hv'
      have l := shape v hv
      unfold blue at l
      simp only [bridge,Arc.has_v,Arc.between] at hv'
      omega
    let old := a.cat bridge (by simp [Adj];omega) off
    have clear : old.Apart band := by
      intro v hv m
      have b := blueStrip_mem m
      rcases Arc.has_cat.mp hv with left|right
      · have l := shape _ left
        unfold blue at l
        omega
      simp only [bridge,Arc.has_v,Arc.between] at right
      omega
    let whole := old.cat band (by simp [Adj];omega) clear
    refine ⟨whole,?_,?_⟩
    · intro v mem
      rcases Arc.has_cat.mp mem with prior|higher
      · rcases Arc.has_cat.mp prior with lower|joint
        · have s := shape _ lower
          unfold blue at s ⊢
          omega
        simp only [bridge,Arc.has_v,Arc.between] at joint
        unfold blue
        omega
      have s := blueStrip_mem higher
      unfold blue
      omega
    intro j hj i hi
    by_cases e : j=h+1
    · subst j
      exact Arc.step_right (blueStrip_step hi)
    exact Arc.step_left (Arc.step_left (steps j (by omega) i hi))

theorem blue_chain (k h : Nat) :
    ∃ a : Arc (3,3) (2,3), (∀ v, a.Has v → blue k h v) ∧
      ∀ j, j≤h → ∀ i, i<k → a.Step (hit j i) (east j i) := by
  obtain ⟨a,shape,steps⟩ := blue_body k h
  let cap := Arc.detour 2 1 (8*(h:Int)+6) 3 (by decide) (by omega)
  have limits (v) (mem : cap.Has v) : 1≤v.1 ∧ v.1≤2 ∧ 3≤v.2 ∧ v.2≤8*(h:Int)+6 ∧
      (v.1=1 ∨ v.2=3 ∨ v.2=8*(h:Int)+6) := by
    have p := Arc.detour_has (x:=2) (y:=1) (s:=8*(h:Int)+6) (t:=3) (by decide) (by omega) mem
    unfold Arc.between at p
    omega
  have off : a.Apart cap := by
    intro v hv mem
    have m := limits v mem
    have l := (shape _ hv).1
    omega
  refine ⟨a.cat cap (by simp [Adj]) off,?_,fun j hj i hi => Arc.step_left (steps j hj i hi)⟩
  intro v hv
  rcases Arc.has_cat.mp hv with old|endPart
  · exact (shape _ old).2
  have s := limits _ endPart
  unfold blue
  omega

#print axioms blueStrip
#print axioms blueStrip_step
#print axioms blueStrip_mem
#print axioms blue_chain
end Geo.Comb
