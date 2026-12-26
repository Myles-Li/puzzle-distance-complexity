-- SPDX-License-Identifier: MIT
-- 横竖流水线、预排和末排的逐步接合。预排和末排使用同一局部置换原语。
import models.GoodCargo
import models.BlankNormal
import sparse.Delivery
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n k N M P R C : Nat} {F G H : Nat → Cell} {I : Nat → Nat} {A : Board} {b : Cell}

theorem prepare (place : Placement P) (s : Scale n k) (src : Homes n k N b G)
    (dst : Homes n k N b H) (blank : Core k b) (loss : n*n-N ≤ 58*(n*k))
    (paid : total N (fun j => dist (G j) (H j)) ≤ R*(n*n*k)) (A : Board) :
    ∃ B, Run n A B b b (P*(R+59)*(n*n*k)) ∧ ∀ j, j<N → B (H j)=A (G j) := by
  obtain ⟨B,r,e⟩ := place s.lo s.fit s.ceil src dst (blank.valid s.fit) blank.safe A
  refine ⟨B,r.weaken ?_,e⟩
  rw [Nat.mul_assoc P]
  apply Nat.mul_le_mul_left
  have cap := Nat.mul_le_mul_left n loss
  rw [Nat.mul_left_comm n 58,← Nat.mul_assoc n n k] at cap
  rw [Nat.add_mul]
  omega

theorem final_cost (r : Route n k A N F) (s : Sample M N I)
    (paid : total N (fun j => dist (G j) (F j)) ≤ C*(n*n*k)) :
    total M (fun i => dist (G (I i)) (target A F (I i))) ≤ (C+62)*(n*n*k) := by
  have low := s.below (fun j => dist (G j) (target A F j))
  have point := total_mono N (f:=fun j => dist (G j) (target A F j))
    (g:=fun j => dist (G j) (F j) + dist (A (F (j+1))) (F j))
    (fun j _ => by dsimp only; rw [dist_symm (A (F (j+1))) (F j)]; exact tri _ _ _)
  rw [total_add] at point
  rw [Nat.add_mul]
  exact Nat.le_trans low (Nat.le_trans point (Nat.add_le_add paid r.detour))

def transit (C P : Nat) := P*(C+59) + (62+C) + P*(C+62+59)

-- 留出至多 58nk 个未覆盖位置，其余真正归位，无需与预备格或输入空格作任何对换。
theorem freight (deliver : Delivery C) (place : Placement P) (s : Scale n k)
    (a : IsBoard n A) :
    ∃ B b M H, Run n A B (angle k) b (mass n A + transit C P*(n*n*k)) ∧
      n*n-M ≤ 58*(n*k) ∧ Sep M H ∧ ∀ i, i<M → inside n (H i) ∧ B (H i)=H i := by
  obtain ⟨N,F,r⟩ := routes s a
  obtain ⟨pre,post,p,q,lo,hi,transport⟩ := deliver s.lo s.fit r.size r.visits
  have c := r.visits.core
  have bound : total N (fun j => dist (F (j+1)) (pre j)) ≤ C*(n*n*k) := by
    rw [total_change N (g:=fun j => dist (pre j) (F (j+1))) (fun _ _ => dist_symm _ _)]
    exact lo
  obtain ⟨X,u,inpos⟩ := prepare place s (r.shifted s) p (c _ (by omega))
    (by have := r.lost; omega) bound A
  obtain ⟨Y,v,outpos⟩ := transport X
  obtain ⟨M,I,sample,homes,lose⟩ := select_cargo s a r
  obtain ⟨B,w,e⟩ := prepare place s (sample.homes q) homes (c _ (by omega))
    lose (final_cost r sample hi) Y
  refine ⟨B,F N,M,_,?_,lose,homes.distinct,?_⟩
  · rw [← r.start]
    apply ((u.trans v).trans w).weaken
    have h := r.bound s
    unfold travel at h
    unfold transit
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega
  intro i h
  refine ⟨homes.inside _ h,?_⟩
  rw [e _ h,outpos _ (sample.bound i h),inpos _ (sample.bound i h)]
  rfl

#print axioms freight
end Freight


