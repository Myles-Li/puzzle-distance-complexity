-- SPDX-License-Identifier: MIT
-- 精确枚举全盘。先得逐环顺序，再跳过备用格，确保起点不变。
import models.TourStep
namespace Freight
open SlideCore SharedLine

variable {n M L : Nat} {A : Board} {b : Cell} {F G : Nat → Cell}

def charge (A : Board) (M : Nat) (F : Nat → Cell) :=
  total M (fun j => dist (A (F (j+1))) (F j))

theorem push_charge (q : Cell) :
    charge A (M+1) (push (M+1) F q) = charge A M F + dist (A q) (F M) := by
  unfold charge
  rw [total,push_here,push_old (Nat.lt_succ_self M)]
  apply congrArg (· + dist (A q) (F M))
  exact total_change _ fun i hi => by rw [push_old (Nat.succ_lt_succ hi),push_old (by omega : i<M+1)]

theorem tour_ind (perm : IsBoard n A) (hb : inside n b) (size : M < n*n) :
    ∃ F a, F 0 = b ∧ Sep (M+1) F ∧ (∀ i, i < M+1 → inside n (F i)) ∧
      OpenRing n A (Pending n (M+1) F) (F M) a (charge A M F) := by
  induction M with
  | zero =>
    let F : Nat → Cell := fun _ => b
    have e : Pending n (0+1) F = fun x => inside n x ∧ b≠x := by
      funext x; apply propext
      exact ⟨fun h => ⟨h.1,fun a => h.2 ⟨0,by omega,a⟩⟩,
        fun h => ⟨h.1,fun ⟨_,_,eq⟩ => h.2 eq⟩⟩
    refine ⟨F,A b,rfl,by intro i j hi hj _; omega,fun _ _ => hb,?_⟩
    rw [e]
    exact open_start perm hb
  | succ M ih =>
    obtain ⟨F,a,root,d,ok,r⟩ := ih (by omega)
    obtain ⟨q,hq,move⟩ := next_ring r (fresh size F)
    obtain ⟨a',r'⟩ := step_ring perm r hq
      (V:=Pending n (M+1+1) (push (M+1) F q)) (fun _ => pending_next) move
    refine ⟨push (M+1) F q,a',?_,push_sep d hq.2,push_all ok hq.1,?_⟩
    · rw [push_old (Nat.zero_lt_succ M),root]
    rw [push_charge,push_here]
    exact r'

theorem tour (perm : IsBoard n A) (hb : inside n b) :
    ∃ M F, M+1=n*n ∧ F 0 = b ∧ Sep (M+1) F ∧ (∀ i, i < M+1 → inside n (F i)) ∧
      (∀ p, inside n p → Covers (M+1) F p) ∧ charge A M F ≤ 2*(n*n)+2*n := by
  have pos : 0<n := by have := hb.1; omega
  have s := Nat.mul_pos pos pos
  obtain ⟨F,a,root,d,ok,r⟩ := tour_ind perm hb (show n*n-1<n*n by omega)
  refine ⟨_,F,by omega,root,d,ok,fun _ hp => full d ok (by omega) hp,?_⟩
  have := rank_le r.root
  rcases r.price with h|h <;> omega

-- 抽取子序列时在两个保留点之间每删一点至多付 2n。若末点也删掉，
-- 其 2n 留到下一个保留点再付。
theorem compress (P : Cell → Prop) (hb : P (F 0))
    (ok : ∀ i, i < M+1 → inside n (F i)) (d : Sep (M+1) F) (A : Board) :
    ∃ L G, L ≤ M ∧ G 0=F 0 ∧ Sep (L+1) G ∧ (∀ i, i<L+1 → P (G i)) ∧
      (∀ x, Covers (L+1) G x ↔ Covers (M+1) F x ∧ P x) ∧
      charge A L G + dist (F M) (G L) ≤ charge A M F + (2*n)*(M-L) := by
  induction M with
  | zero =>
    refine ⟨0,F,Nat.le_refl _,rfl,d,?_,?_,by simp [dist]⟩
    · intro i hi; rw [show i=0 by omega]; exact hb
    · intro x
      constructor
      · intro e
        refine ⟨e,?_⟩
        obtain ⟨i,hi,rfl⟩ := e
        rw [show i=0 by omega]; exact hb
      exact And.left
  | succ M ih =>
    have old (i) (hi : i<M+1) := ok i (by omega)
    obtain ⟨L,G,hl,root,sep,good,cov,cost⟩ :=
      ih old (fun i j hi hj => d i j (by omega) (by omega))
    have adv : charge A (M+1) F = charge A M F + dist (A (F (M+1))) (F M) := rfl
    have add (x) : Covers (M+1+1) F x ↔ Covers (M+1) F x ∨ F (M+1)=x := by
      constructor
      · rintro ⟨i,hi,e⟩
        by_cases t : i=M+1
        · subst i; exact Or.inr e
        exact Or.inl ⟨i,by omega,e⟩
      rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      exact ⟨M+1,by omega,e⟩
    by_cases keep : P (F (M+1))
    · have new : ¬ Covers (L+1) G (F (M+1)) := by
        intro h
        obtain ⟨i,hi,e⟩ := ((cov _).mp h).1
        have := d i (M+1) (by omega) (by omega) e
        omega
      refine ⟨L+1,push (L+1) G (F (M+1)),by omega,?_,push_sep sep new,push_all good keep,?_,?_⟩
      · rw [push_old (Nat.zero_lt_succ L),root]
      · intro x; rw [push_cov,cov,add]
        constructor
        · rintro (⟨h,p⟩|e)
          · exact ⟨Or.inl h,p⟩
          exact ⟨Or.inr e,e ▸ keep⟩
        rintro ⟨h,p⟩
        exact h.imp (fun a => ⟨a,p⟩) id
      · rw [push_charge,push_here,show dist (F (M+1)) (F (M+1))=0 by simp [dist],adv,
            show M+1-(L+1)=M-L by omega]
        have := tri (A (F (M+1))) (F M) (G L)
        omega
    refine ⟨L,G,by omega,root,sep,good,?_,?_⟩
    · intro x; rw [cov,add]
      exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,fun h =>
        ⟨h.1.resolve_right (fun e => keep (e.symm ▸ h.2)),h.2⟩⟩
    · obtain ⟨i,hi,eq⟩ := ((cov _).mp ⟨L,by omega,rfl⟩).1
      have valid := old i hi
      rw [eq] at valid
      have := dist_cap (ok (M+1) (by omega)) valid
      rw [adv,show M+1-L=M-L+1 by omega,Nat.mul_succ]
      omega

#print axioms tour
#print axioms compress
end Freight


