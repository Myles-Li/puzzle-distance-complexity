-- SPDX-License-Identifier: MIT
import GeoNest

/-! 右下角上行到所有行带的公共起点。开头的两段直线移动过的牌，
    落点严格低于最后一带，因而不会再被两遍访问移动。 -/
namespace Geo
namespace Nest
variable {n q : Nat} {h : Int} {f t : Flow}

def start (n : Nat) (h : Int) :=
  compose (line (n,n) (n,1)) (line (n,1) (h,1))

theorem sound_start (size : 1≤n) (lo : 1≤h) (hi : h≤n) :
    Sound n (n,n) (h,1) (start n h) := by
  apply Sound.join (b:=(n,1))
  all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega

theorem start_split (size : 1≤n) (hi : h<n) (v : XY) :
    start n h v=⟨v,0⟩ ∨
      h<(start n h v).pos.1 ∧ (start n h v).cost=md v (start n h v).pos := by
  have le : (1:Int) ≤ (n:Int) := by omega
  have up : h≤(n:Int) := by omega
  by_cases b : v.1=(n:Int) ∧ 1≤v.2 ∧ v.2<(n:Int)
  · have hor : line (n,n) (n,1) v = ⟨(v.1,v.2+1),1⟩ := by
      rw [line_left le,if_pos b]
    have ver : line (n,1) (h,1) (v.1,v.2+1)=⟨(v.1,v.2+1),0⟩ := by
      rw [line_up up,if_neg]
      simp only
      omega
    right
    simp only [start,compose,hor,ver,md]
    omega
  have hor : line (n,n) (n,1) v=⟨v,0⟩ := by rw [line_left le,if_neg b]
  rw [start,idle_before hor,line_up up]
  split
  · right
    simp only [md]
    omega
  exact Or.inl rfl

theorem start_fixed (size : 1≤n) (hi : h≤n) (v : XY) (row : v.1<h) :
    start n h v=⟨v,0⟩ := by
  have a : line (n,n) (n,1) v=⟨v,0⟩ := by
    rw [line_left (by omega),if_neg]
    omega
  rw [start,idle_before a,line_up hi,if_neg]
  omega

theorem start_metric (size : 1≤n) (hi : h<n) (seal : Sealed h t) (short : Metric t) :
    Metric (compose (start n h) t) := by
  intro v
  rcases start_split size hi v with idle|⟨row,cost⟩
  · rw [idle_before idle]
    exact short _
  rw [idle_after (seal.1 _ (Or.inl row))]
  exact cost

theorem start_reads (size : 1≤n) (hi : edge q≤n) {p : Nat → Perm q}
    (read : Reads p q f) : Reads p q (compose (start n (edge q)) f) := by
  intro j hj i
  rw [idle_before]
  · exact read j hj i
  apply start_fixed size hi
  simp only [axis,edge]
  omega

end Nest

open Nest

theorem build_network {n q : Nat} (two : 2≤q) (fit : 256*q≤n)
    (bands : ∀ a : Int, 3≤a → a+6≤n → Ribbon n q a) : Network n q := by
  have top : edge q<(n:Int) := by unfold edge; omega
  have enough : edge q≤(n:Int) := by omega
  obtain ⟨t,spec⟩ := tape_all (by omega : 3≤n) enough bands q (Nat.le_refl _)
  refine ⟨(edge q,3),compose (start n (edge q)) t,?_⟩
  intro p
  obtain ⟨f,g,hf,hg,_,seal,short,e,read⟩ := spec p
  refine ⟨(1,1),compose (start n (edge q)) f,g,?_,hg,?_,?_,
    start_metric (by omega) top seal short,start_reads (by omega) enough read⟩
  · apply Sound.join (b:=(edge q,1))
    · apply sound_start <;> first | assumption | (unfold edge; omega) | omega
    exact @hf
  · simp
    omega
  intro v
  rw [compose_assoc,e]

#print axioms build_network
end Geo
