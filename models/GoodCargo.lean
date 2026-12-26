-- SPDX-License-Identifier: MIT
-- 收尾只选择真目标落在可用核心格的数字。两个长度 N 的无重表至少有 2N−n² 个公共位置。
import models.CoreOrder
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n k N M t : Nat} {I : Nat → Nat} {F X Y : Nat → Cell} {A : Board} {b : Cell}

structure Sample (M N : Nat) (I : Nat → Nat) : Prop where
  sep : Sep M I
  bound : ∀ j, j<M → I j<N

theorem Sample.below (s : Sample M N I) (w : Nat → Nat) :
    total M (fun i => w (I i)) ≤ total N w :=
  inc_total (g:=id) s.sep (fun i h => ⟨I i,s.bound i h,rfl⟩) w

theorem Sample.homes (s : Sample M N I) (h : Homes n k N b F) :
    Homes n k M b (fun i => F (I i)) := by
  refine ⟨fun i hi => h.inside _ (s.bound i hi),fun i hi => h.safe _ (s.bound i hi),
    fun i hi => h.full _ (s.bound i hi),?_⟩
  intro i j hi hj e
  exact s.sep i j hi hj (h.distinct _ _ (s.bound _ hi) (s.bound _ hj) e)

-- 维护已处理两表的并集。每次要么添入已命中的下标，要么添入一个新的盘格。
theorem intersect_aux (x : Sep t X) (y : Sep N Y) :
    ∃ M I L Z, Sample M t I ∧ (∀ i, i<M → Covers N Y (X (I i))) ∧
      M+L=t+N ∧ Sep L Z ∧ (∀ p, Covers L Z p ↔ Covers N Y p ∨ Covers t X p) := by
  induction t with
  | zero =>
    refine ⟨0,id,N,Y,⟨by intro i j hi; omega,fun i hi => hi⟩,by intro i hi; omega,
      by omega,y,?_⟩
    intro p
    exact ⟨Or.inl,fun h => h.resolve_right (by rintro ⟨i,hi,_⟩; omega)⟩
  | succ t ih =>
    obtain ⟨M,I,L,Z,s,hit,sz,d,union⟩ := ih (fun i j hi hj => x i j (by omega) (by omega))
    have cov (p) : Covers (t+1) X p ↔ Covers t X p ∨ X t=p := by
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases a : i=t
        · subst i; exact Or.inr e
        exact Or.inl ⟨i,by omega,e⟩
      rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      exact ⟨t,by omega,e⟩
    by_cases h : Covers N Y (X t)
    · have fresh : ¬ Covers M I t := by
        rintro ⟨i,hi,e⟩
        have := s.bound i hi; omega
      have bound (i) (hi : i<M) : I i<t+1 := Nat.lt_succ_of_lt (s.bound i hi)
      refine ⟨M+1,push M I t,L,Z,⟨push_sep s.sep fresh,push_all (P:=fun x => x < t+1) bound (Nat.lt_succ_self t)⟩,
        push_all (P:=fun i => Covers N Y (X i)) hit h,by omega,d,?_⟩
      intro p
      rw [union,cov]
      constructor
      · exact fun a => a.imp id Or.inl
      rintro (a|a|a)
      · exact Or.inl a
      · exact Or.inr a
      · exact Or.inl (a ▸ h)
    have fresh : ¬Covers L Z (X t) := by
      intro e
      obtain ⟨i,hi,eq⟩ := ((union _).mp e).resolve_left h
      have := x i t (by omega) (by omega) eq
      omega
    refine ⟨M,I,L+1,push L Z (X t),⟨s.sep,fun i hi => Nat.lt_succ_of_lt (s.bound i hi)⟩,
      hit,by omega,push_sep d fresh,?_⟩
    intro p
    rw [push_cov,union,cov,or_assoc]

theorem intersect (x : Sep N X) (y : Sep N Y) (a : ∀ i, i<N → inside n (X i))
    (b : ∀ i, i<N → inside n (Y i)) :
    ∃ M I, Sample M N I ∧ (∀ i, i<M → Covers N Y (X (I i))) ∧
      n*n-M ≤ 2*(n*n-N) := by
  obtain ⟨M,I,L,Z,s,hit,sz,d,union⟩ := intersect_aux x y
  have ok (i) (hi : i<L) : inside n (Z i) := by
    rcases (union _).mp ⟨i,hi,rfl⟩ with ⟨j,hj,e⟩|⟨j,hj,e⟩
    · rw [← e]; exact b _ hj
    · rw [← e]; exact a _ hj
  have := bounded d ok
  exact ⟨M,I,s,hit,by omega⟩

def target (A : Board) (F : Nat → Cell) (i : Nat) := A (F (i+1))

theorem select_cargo (s : Scale n k) (a : IsBoard n A) (r : Route n k A N F) :
    ∃ M I, Sample M N I ∧ Homes n k M (F N) (fun i => target A F (I i)) ∧
      n*n-M ≤ 58*(n*k) := by
  have x := r.shifted s
  have y := r.kept s
  have d : Sep N (target A F) := fun i j hi hj e =>
    x.distinct i j hi hj (a.inj _ _ (x.inside _ hi) (x.inside _ hj) e)
  have ok (i) (hi : i<N) := a.valid _ (x.inside i hi)
  obtain ⟨M,I,sample,hit,loss⟩ := intersect d y.distinct ok y.inside
  have lose := r.lost
  refine ⟨M,I,sample,⟨fun i hi => ok _ (sample.bound i hi),?_,?_,?_⟩,by omega⟩
  · intro i hi
    obtain ⟨j,hj,e⟩ := hit i hi
    rw [← e]; exact y.safe _ hj
  · intro i hi
    obtain ⟨j,hj,e⟩ := hit i hi
    rw [← e]; exact y.full _ hj
  · intro i j hi hj e
    exact sample.sep _ _ hi hj (d _ _ (sample.bound i hi) (sample.bound j hj) e)

#print axioms select_cargo
end Freight



