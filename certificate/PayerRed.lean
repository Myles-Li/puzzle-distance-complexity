-- SPDX-License-Identifier: MIT
-- 折返主圈。每一带保留四格间距的入口，上下相邻带通过第 4 列连接。
import PayerField
open ClearRows
namespace Geo.Comb
open Payer
set_option maxHeartbeats 1200000
variable {k h j i : Nat} {p : XY}

def liftRed (j : Nat) (v : XY) : XY := (v.2+3,8*(j:Int)+1-v.1)

def redStrip (j : Nat) (lo : 1≤k) :
    Arc (6,8*(j:Int)+4) (6,8*(j:Int)+5) where
  count := 12*k-2
  point i := liftRed j (first 0 k i)
  positive := by omega
  start := by
    dsimp only
    rw [first,if_pos (by omega)]
    simp [liftRed]
    omega
  stop := by
    dsimp only
    rw [first,if_neg (by omega)]
    simp only [liftRed,Prod.mk.injEq]
    omega
  simple := by
    intro i t _ _ eq
    have same : first 0 k i=first 0 k t := by
      simp only [liftRed,Prod.mk.injEq] at eq
      apply Prod.ext <;> omega
    exact first_unique same
  link := by
    intro i hi
    have edge := first_link (n:=0) (i:=i) (k:=k) (by omega)
    rw [if_pos hi] at edge
    simp only [liftRed,Adj] at edge ⊢
    omega

theorem redStrip_step {lo : 1≤k} (hi : i<k) :
    (redStrip j lo).Step (lower j i) (hit j i) := by
  refine ⟨8*i+4,by simp only [redStrip];omega,?_,?_⟩
  all_goals
    simp only [redStrip,first,liftRed,lower,hit]
    repeat' first | split | (simp only [Prod.mk.injEq,and_true,true_and] <;> omega)

theorem base_clear (i k : Nat) :
    (first 0 k i).1 = -1 → ((first 0 k i).2+3)%4≠1 := by
  unfold first
  dsimp only
  repeat' first | split | (simp only <;> omega) | simp

theorem redStrip_mem {lo : 1≤k} (mem : (redStrip j lo).Has p) :
    6≤p.1 ∧ p.1≤4*(k:Int)+4 ∧ 8*(j:Int)+2≤p.2 ∧ p.2≤8*(j:Int)+5 ∧
    (p.2%8=3 → p.1%2=0) ∧ (p.2%8=2 → p.1%4≠1) := by
  obtain ⟨i,hi,rfl⟩ := mem
  have bounds := first_bounds (n:=0) (i:=i) (k:=k) hi
  simp only [Int.ofNat_zero,Int.zero_sub] at bounds
  have clear := base_clear i k
  simp only [redStrip,liftRed]
  omega

def redBody (k h : Nat) (v : XY) :=
  4≤v.1 ∧ v.1≤4*(k:Int)+4 ∧ 2≤v.2 ∧ v.2≤8*(h:Int)+5 ∧
  (v.1≤5 → 5≤v.2 ∧ v.2≤8*(h:Int)+4) ∧ (v.1=5 → v.2%8=4 ∨ v.2%8=5) ∧
  (6≤v.1 → 2≤v.2%8 ∧ v.2%8≤5 ∧ (v.2%8=3 → v.1%2=0) ∧ (v.2%8=2 → v.1%4≠1))

theorem red_body (lo : 1≤k) (h : Nat) :
    ∃ a : Arc (6,4) (6,8*(h:Int)+5),
      (∀ v, a.Has v → redBody k h v) ∧
      ∀ j, j≤h → ∀ i, i<k → a.Step (lower j i) (hit j i) := by
  induction h with
  | zero =>
    refine ⟨redStrip 0 lo,?_,?_⟩
    · intro v hv
      have := redStrip_mem (j:=0) (lo:=lo) hv
      unfold redBody
      omega
    intro j hj i hi
    have eq : j=0 := by omega
    subst j
    exact redStrip_step hi
  | succ h ih =>
    obtain ⟨a,shape,steps⟩ := ih
    let bridge := Arc.detour 5 4 (8*(h:Int)+5) (8*(h:Int)+12) (by decide) (by omega)
    let band := redStrip (h+1) lo
    have limits (v) (mem : bridge.Has v) : 4≤v.1 ∧ v.1≤5 ∧
        8*(h:Int)+5≤v.2 ∧ v.2≤8*(h:Int)+12 ∧ (v.1=5 → v.2%8=4 ∨ v.2%8=5) := by
      have p := Arc.detour_has (x:=5) (y:=4) (s:=8*(h:Int)+5) (t:=8*(h:Int)+12)
        (by decide) (by omega) mem
      unfold Arc.between at p
      omega
    have off : a.Apart bridge := by
      intro v hv hv'
      have l := shape v hv
      have b := limits v hv'
      unfold redBody at l
      omega
    let old := a.cat bridge (by simp [Adj]) off
    have clear : old.Apart band := by
      intro v hv m
      have b := redStrip_mem (j:=h+1) (lo:=lo) m
      rcases Arc.has_cat.mp hv with left|right
      · have l := shape _ left
        unfold redBody at l
        omega
      have l := limits _ right
      omega
    let whole := old.cat band (by simp [Adj];omega) clear
    refine ⟨whole,?_,?_⟩
    · intro v mem
      rcases Arc.has_cat.mp mem with prior|higher
      · rcases Arc.has_cat.mp prior with lower|joint
        · have s := shape _ lower
          unfold redBody at s ⊢
          omega
        have s := limits _ joint
        unfold redBody
        omega
      have s := redStrip_mem (j:=h+1) (lo:=lo) higher
      unfold redBody
      omega
    intro j hj i hi
    by_cases e : j=h+1
    · subst j
      exact Arc.step_right (redStrip_step hi)
    exact Arc.step_left (Arc.step_left (steps j (by omega) i hi))

#print axioms redStrip
#print axioms redStrip_step
#print axioms redStrip_mem
#print axioms red_body

theorem red_chain (lo : 1≤k) (h : Nat) :
    ∃ a : Arc (6,4) (5,4), (∀ v, a.Has v → red k h v) ∧
      ∀ j, j≤h → ∀ i, i<k → a.Step (lower j i) (hit j i) := by
  obtain ⟨a,shape,steps⟩ := red_body lo h
  let cap := Arc.detour 5 2 (8*(h:Int)+5) 4 (by decide) (by omega)
  have limits (v) (mem : cap.Has v) : 2≤v.1 ∧ v.1≤5 ∧ 4≤v.2 ∧ v.2≤8*(h:Int)+5 ∧
      (v.1=2 ∨ v.2=4 ∨ v.2=8*(h:Int)+5) := by
    have p := Arc.detour_has (x:=5) (y:=2) (s:=8*(h:Int)+5) (t:=4) (by decide) (by omega) mem
    unfold Arc.between at p
    omega
  have off : a.Apart cap := by
    intro v hv mem
    have m := limits v mem
    have l := shape _ hv
    unfold redBody at l
    omega
  refine ⟨a.cat cap (by simp [Adj]) off,?_,fun j hj i hi => Arc.step_left (steps j hj i hi)⟩
  intro v hv
  rcases Arc.has_cat.mp hv with old|endPart
  · have s := shape _ old
    unfold redBody at s
    unfold red
    omega
  have s := limits _ endPart
  unfold red
  omega

#print axioms red_chain

end Geo.Comb
