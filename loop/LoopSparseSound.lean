-- Hamilton 路声性。守卫两侧都必须使用，两个文字端口不可能同时从两端进入或离开。
import LoopSparseFormula
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

variable {f : Formula} {R : Node → Node → Prop}
abbrev Use (f : Formula) (R : Node → Node → Prop) :=
  Flow (live f) (arc f) (K 0) (lastK f) R

theorem guard_direction (h : Use f R) {i j : Nat} (hi : i<f.vars) (hj : j≤span f i) :
    (R (prior i j) (G i j) ∧ R (G i j) (later f i j)) ∨
    (R (later f i j) (G i j) ∧ R (G i j) (prior i j)) := by
  have g : live f (G i j) := ⟨hi,hj⟩
  obtain ⟨a,ha⟩ := h.enter g (by simp)
  obtain ⟨b,hb⟩ := h.leave g (by simp [lastK])
  have x := guard_neighbor (h.edge ha).1 (Or.inr (h.edge ha).2.2)
  have y := guard_neighbor (h.edge hb).2.1 (Or.inl (h.edge hb).2.2)
  rcases x with x|x <;> rcases y with y|y <;> subst a <;> subst b
  · exact False.elim (h.noBack ha hb)
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact False.elim (h.noBack ha hb)

theorem both_in (h : Use f R) {i j : Nat}
    (a : R (G i j) (A i j)) (b : R (G i (j+1)) (B i j)) : False := by
  obtain ⟨x,hx⟩ := h.leave (h.edge a).2.1 (by simp [lastK])
  obtain ⟨y,hy⟩ := h.leave (h.edge b).2.1 (by simp [lastK])
  have u : x=C (site f i j) := by
    rcases A_neighbor (Or.inl (h.edge hx).2.2) with e|e|e
    · subst x; exact False.elim (h.noBack a hx)
    · subst x; cases h.enters hx b
    · exact e
  have v : y=C (site f i j) := by
    rcases B_neighbor (Or.inl (h.edge hy).2.2) with e|e|e
    · subst y; exact False.elim (h.noBack b hy)
    · subst y; cases h.enters hy a
    · exact e
  subst x; subst y
  cases h.enters hx hy

theorem both_out (h : Use f R) {i j : Nat}
    (a : R (A i j) (G i j)) (b : R (B i j) (G i (j+1))) : False := by
  obtain ⟨x,hx⟩ := h.enter (h.edge a).1 (by simp)
  obtain ⟨y,hy⟩ := h.enter (h.edge b).1 (by simp)
  have u : x=C (site f i j) := by
    rcases A_neighbor (Or.inr (h.edge hx).2.2) with e|e|e
    · subst x; exact False.elim (h.noBack a hx)
    · subst x; cases h.leaves hx b
    · exact e
  have v : y=C (site f i j) := by
    rcases B_neighbor (Or.inr (h.edge hy).2.2) with e|e|e
    · subst y; exact False.elim (h.noBack b hy)
    · subst y; cases h.leaves hy a
    · exact e
  subst x; subst y
  cases h.leaves hx hy

theorem step_pair (h : Use f R) {i j : Nat} (hi : i<f.vars) (hj : j<span f i) :
    (R (prior i j) (G i j) ∧ R (G i j) (A i j) ∧ R (B i j) (G i (j+1))) ∨
    (R (G i j) (prior i j) ∧ R (A i j) (G i j) ∧ R (G i (j+1)) (B i j)) := by
  have now := guard_direction h (j:=j) hi (by omega)
  have after := guard_direction h (j:=j+1) hi (by omega)
  rw [later,if_neg (by omega)] at now
  rw [prior,if_neg (by omega),Nat.add_sub_cancel] at after
  have seq : (R (prior i j) (G i j) ∧ R (G i j) (A i j) ∧ R (B i j) (G i (j+1))) ∨
      (R (G i j) (prior i j) ∧ R (A i j) (G i j) ∧ R (G i (j+1)) (B i j)) := by
    rcases now with a|a <;> rcases after with b|b
    · exact Or.inl ⟨a.1,a.2,b.1⟩
    · exact False.elim (both_in h a.2 b.2)
    · exact False.elim (both_out h a.1 b.1)
    · exact Or.inr ⟨a.2,a.1,b.2⟩
  exact seq

theorem propagate (h : Use f R) {i j : Nat} (hi : i<f.vars) (hj : j<span f i) :
    (R (L i) (G i 0) ∧ R (G i j) (A i j) ∧ R (B i j) (G i (j+1))) ∨
    (R (G i 0) (L i) ∧ R (A i j) (G i j) ∧ R (G i (j+1)) (B i j)) := by
  induction j with
  | zero => exact step_pair h hi hj
  | succ j ih =>
    have seq := step_pair h hi hj
    rw [prior,if_neg (by omega),Nat.succ_sub_one] at seq
    have e := ih (by omega)
    rcases e with e|e <;> rcases seq with s|s
    · exact Or.inl ⟨e.1,s.2⟩
    · exact False.elim (h.noBack e.2.2 s.1)
    · exact False.elim (h.noBack e.2.2 s.1)
    · exact Or.inr ⟨e.1,s.2⟩

#print axioms propagate
end LoopLock.Sparse

namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node
variable {f : Formula} {R : Node → Node → Prop}

theorem clause_enter (h : Use f R) {j : Nat} (hj : j<f.clauses) :
    ∃ i k, i<f.vars ∧ k<span f i ∧
      ((R (A i k) (C j) ∧ f.has i j true=true) ∨
       (R (B i k) (C j) ∧ f.has i j false=true)) := by
  obtain ⟨x,e⟩ := h.enter (x:=C j) hj (by simp)
  have a := (h.edge e).2.2
  have valid := (h.edge e).1
  cases x <;> simp [arc] at a
  · cases a.1
    exact ⟨_,_,valid.1,valid.2,Or.inl ⟨e,a.2⟩⟩
  · cases a.1
    exact ⟨_,_,valid.1,valid.2,Or.inr ⟨e,a.2⟩⟩

open Classical in
theorem flow_sat (h : Use f R) : Sat f := by
  let truth := fun i => decide (R (L i) (G i 0))
  refine ⟨truth,?_⟩
  intro j hj
  obtain ⟨i,k,hi,hk,e⟩ := clause_enter h hj
  refine ⟨i,hi,?_⟩
  rcases propagate h hi hk with p|p
  · have t : truth i=true := decide_eq_true p.1
    rw [t]
    rcases e with a|b
    · exact a.2
    · cases h.leaves b.1 p.2.2
  · have t : truth i=false := decide_eq_false (h.noBack p.1)
    rw [t]
    rcases e with a|b
    · cases h.leaves a.1 p.2.1
    · exact b.2

theorem sat_sound {xs : List Node} (e : Enumeration (live f) xs)
    (ham : Hamiltonian (nodes (expand xs)) (edges (expand xs) (wire (arc f)))) : Sat f := by
  obtain ⟨_,h⟩ := flow_of_hamilton e (network f) ham
  exact flow_sat h

#print axioms sat_sound
end LoopLock.Sparse
