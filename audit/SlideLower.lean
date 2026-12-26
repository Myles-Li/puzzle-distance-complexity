-- SPDX-License-Identifier: MIT
-- 用四个不交的正方形作显式双交换。下界不借用滑块可达性充分条件。
import SlideEnergy
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace SlideCore
def corner (n : Nat) : Cell := (n-1,n-1)
def Solvable (n : Nat) (A : Board) (a : Cell) := ∃ k, Run n A id a (corner n) k
def Major (n k : Nat) := ∀ A a, Solvable n A a → Run n A id a (corner n) k

namespace Finishing
open Lane
variable {n k r i j : Nat} {A : Board}
def Laid (r k : Nat) (A : Board) :=
  ∀ i j, i<r → j<r →
    A (i,j)=(if i*r+j<k then (i+2*r,j) else (i,j)) ∧
    A (i+2*r,j)=(if i*r+j<k then (i,j) else (i+2*r,j))

theorem index_lt (r : Nat) {i j : Nat} (hj : j<r) : i*r+j<(i+1)*r := by
  rw [Nat.succ_mul]; omega
theorem index_same {a b : Nat} (hj : j<r) (hb : b<r) (e : i*r+j=a*r+b) :
    i=a ∧ j=b := by
  by_cases l : i<a
  · have h : (i+1)*r≤a*r := Nat.mul_le_mul_right r l
    have z := index_lt (i:=i) r hj
    omega
  by_cases g : a<i
  · have h : (a+1)*r≤i*r := Nat.mul_le_mul_right r g
    have z := index_lt (i:=a) r hb
    omega
  have eq : i=a := by omega
  subst a; exact ⟨rfl,by omega⟩

-- 四格的行号是 i,i+r,i+2r,i+3r，列号均为 j。
def put4 (r i j : Nat) (A : Board) : Board :=
  swap (i+r,j) (i+3*r,j) (swap (i,j) (i+2*r,j) A)

theorem put4_effect (p : Laid r k A) (hi : i<r) (hj : j<r) (eq : i*r+j=k) :
    Laid r (k+1) (put4 r i j A) := by
  intro a b ha hb
  have slot (u v : Nat) (hu : u<r) : (u,v)≠(i+r,j) ∧ (u,v)≠(i+3*r,j) ∧
      (u+2*r,v)≠(i+r,j) ∧ (u+2*r,v)≠(i+3*r,j) := by
    simp only [Ne,Prod.mk.injEq]; omega
  obtain ⟨d1,d2,d3,d4⟩ := slot a b ha
  unfold put4
  rw [sw_away _ d1 d2,sw_away _ d3 d4]
  by_cases same : a*r+b=k
  · obtain ⟨rfl,rfl⟩ := index_same hb hj (same.trans eq.symm)
    obtain ⟨u,v⟩ := p a b ha hb
    simp only [sw_left,sw_right,u,v,if_neg (show ¬a*r+b<k by omega),if_pos (show a*r+b<k+1 by omega),and_self]
  have ab : (a,b)≠(i,j) := by
    intro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; contradiction
  have uv : (a+2*r,b)≠(i+2*r,j) := by
    intro e; apply ab
    obtain ⟨u,v⟩ := Prod.mk.inj e; exact Prod.ext (by simp; omega) v
  have low : (a,b)≠(i+2*r,j) := by simp only [Ne,Prod.mk.injEq]; omega
  have high : (a+2*r,b)≠(i,j) := by simp only [Ne,Prod.mk.injEq]; omega
  rw [sw_away _ ab low,sw_away _ high uv]
  have cut : a*r+b<k+1 ↔ a*r+b<k := by omega
  simpa only [cut] using p a b ha hb

theorem put4_run (hn : 5≤n) (hr : 4*r≤n) (hi : i<r) (hj : j<r) (A : Board) :
    Run n A (put4 r i j A) (corner n) (corner n) (rate n) := by
  apply local_transport.2 A (whole hn)
  all_goals simp only [within,corner,Ne,Prod.mk.injEq] <;> omega

theorem lay (hn : 5≤n) (hr : 4*r≤n) (rp : 0<r) (hk : k≤r*r) :
    ∃ A, Solvable n A (corner n) ∧ Laid r k A := by
  induction k with
  | zero =>
    refine ⟨id,⟨0,.stop ?_⟩,?_⟩
    · simp [inside,corner]; omega
    intro i j _ _
    simp [Nat.not_lt_zero]
  | succ k ih =>
    obtain ⟨B,⟨l,h⟩,p⟩ := ih (by omega)
    have hi : k/r<r := (Nat.div_lt_iff_lt_mul rp).mpr (by omega)
    have hj := Nat.mod_lt k rp
    have eq : k/r*r+k%r=k := by rw [Nat.mul_comm,Nat.div_add_mod]
    exact ⟨_,⟨_,(put4_run hn hr hi hj B).reverse.trans h⟩,put4_effect p hi hj eq⟩

theorem hard (hn : 5≤n) (hr : 4*r≤n) (rp : 0<r) :
    ∃ A, Solvable n A (corner n) ∧
      ∀ k, Run n A id (corner n) (corner n) k → r^3≤k := by
  obtain ⟨A,sol,p⟩ := lay hn hr rp (Nat.le_refl _)
  refine ⟨A,sol,?_⟩
  intro k run
  have hi := work_run run
  rw [work_zero,Nat.zero_add] at hi
  have lo : r*(r*(2*r))≤work n A := by
    apply box_lower (by omega)
    intro i j il jl
    have idlt : i*r+j<r*r := Nat.lt_of_lt_of_le (index_lt r jl) (Nat.mul_le_mul_right _ il)
    rw [(p i j il jl).1,if_pos idlt]
    simp [dist]; omega
  have eff : r*(r*(2*r))=2*r^3 := by
    rw [Nat.mul_left_comm r 2 r,Nat.mul_left_comm r 2 (r*r),Nat.pow_succ,Nat.pow_two,
      Nat.mul_assoc r r r]
  rw [eff] at lo; omega

theorem positive (hn : 2≤n) (h : Major n k) : 0<k := by
  let c : Cell := (n-1,n-2)
  have b : inside n (corner n) := by simp [inside,corner]; omega
  have hc : inside n c := by simp [inside,c]; omega
  have adj : dist (corner n) c=1 := by simp [dist,corner,c]; omega
  have w := (Run.single id b hc adj).reverse
  have r := h _ _ ⟨_,w⟩
  have ne : c≠corner n := by simp [c,corner]; omega
  cases k with
  | zero =>
    have eq : ∀ {B : Board} {s t : Cell}, Run n B id s t 0 → s=t := by
      intro B s t u; cases u; rfl
    exact False.elim (ne (eq r))
  | succ => omega

theorem lower (hn : 2≤n) (h : Major n k) : n^3≤2^9*k := by
  by_cases big : 5≤n
  · let r := n/4
    have hr : 4*r≤n := by dsimp only [r]; omega
    have rp : 0<r := by dsimp only [r]; omega
    have e : n≤7*r := by dsimp only [r]; omega
    obtain ⟨A,sol,g⟩ := hard big hr rp
    have b := g k (h _ _ sol)
    have q := Nat.pow_le_pow_left e 3
    rw [Nat.mul_pow] at q
    exact Nat.le_trans q (Nat.mul_le_mul (by decide) b)
  have z := positive hn h
  have l := Nat.pow_le_pow_left (show n≤4 by omega) 3
  exact Nat.le_trans l (by omega)
end Finishing
end SlideCore

#print axioms SlideCore.Finishing.hard
#print axioms SlideCore.Finishing.lower
