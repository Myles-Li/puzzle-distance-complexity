-- 稀疏端口：每个所选子句只出现于一条变量链，检查无重复与覆盖范围。
import LoopSparseConstruct
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

def bodyDom (f : Formula) (w : Choice) (i k : Nat) : Node → Prop
  | G a b | A a b | B a b => a=i ∧ b<k
  | C b => w b=i ∧ b ∈ sites f i ∧ index b (sites f i)<k
  | _ => False

def partDom (f : Formula) (w : Choice) (i k : Nat) : Node → Prop
  | G a b | A a b | B a b => a=i ∧ b=k
  | C b => w b=i ∧ b ∈ sites f i ∧ index b (sites f i)=k
  | _ => False

def coreDom (f : Formula) (w : Choice) (i : Nat) : Node → Prop
  | G a b => a=i ∧ b≤span f i
  | A a b | B a b => a=i ∧ b<span f i
  | C b => w b=i ∧ b ∈ sites f i
  | _ => False

def rowDom (f : Formula) (w : Choice) (i : Nat) : Node → Prop
  | G a b => a=i ∧ b≤span f i
  | A a b | B a b => a=i ∧ b<span f i
  | C b => w b=i ∧ b ∈ sites f i
  | L a | U a => a=i
  | _ => False

def throughDom (f : Formula) (w : Choice) (k : Nat) : Node → Prop
  | G a b => a<k ∧ b≤span f a
  | A a b | B a b => a<k ∧ b<span f a
  | C b => w b<k ∧ b ∈ sites f (w b)
  | L a | U a => a<k
  | K a => 1≤a ∧ a≤k

def orderDom (f : Formula) (w : Choice) : Node → Prop
  | C b => w b<f.vars ∧ b ∈ sites f (w b)
  | p => live f p

theorem part_enum (f : Formula) (w : Choice) (i j : Nat) (hj : j<span f i) :
    Enumeration (partDom f w i j) (piece f w i j) := by
  constructor
  · unfold piece; split <;> simp [uniq]
  · intro p
    cases p <;> simp [partDom,piece] <;> split <;> simp_all
    · rw [←site_eq hj]
      exact ⟨fun e => ⟨by rw [e]; assumption,e⟩,And.right⟩
    · intro a m b
      have u := (site_eq hj).mpr (And.intro m b)
      rw [u] at a
      contradiction

theorem body_enum (f : Formula) (w : Choice) (i k : Nat) (hk : k≤span f i) :
    Enumeration (bodyDom f w i k) (body f w i k) := by
  induction k with
  | zero =>
    refine ⟨True.intro,?_⟩
    intro p; cases p <;> simp [body,bodyDom] <;> omega
  | succ k ih =>
    have e := part_enum f w i k (by omega)
    have ih := ih (by omega)
    rw [body]
    constructor
    · refine uniq_cat.mpr ⟨ih.diff,e.diff,?_⟩
      intro p a b
      rw [ih.mem] at a
      rw [e.mem] at b
      cases p <;> simp [bodyDom,partDom] at a b <;> omega
    · intro p
      rw [mem_cat,ih.mem,e.mem]
      cases p <;> simp [bodyDom,partDom] <;> try omega
      constructor
      · rintro (⟨h,m,a⟩|⟨h,m,a⟩) <;> exact ⟨h,m,by omega⟩
      · rintro ⟨h,m,a⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|l
        · exact Or.inl ⟨h,m,l⟩
        · exact Or.inr ⟨h,m,l⟩

theorem core_enum (f : Formula) (w : Choice) (i : Nat) :
    Enumeration (coreDom f w i) (core f w i) := by
  have h := body_enum f w i (span f i) (Nat.le_refl _)
  constructor
  · refine uniq_cat.mpr ⟨h.diff,by simp [uniq],?_⟩
    intro p a b
    rw [h.mem] at a
    simp at b
    subst p; simp [bodyDom] at a
  · intro p
    rw [core,mem_cat,h.mem]
    cases p <;> simp [bodyDom,coreDom] <;> try omega
    exact fun _ h => index_lt h

theorem row_enum (f : Formula) (x : Truth) (w : Choice) (i : Nat) :
    Enumeration (rowDom f w i) (row f x w i) := by
  have h := core_enum f w i
  rw [row]
  constructor
  · split
    · rw [uniq,uniq_cat]
      simp [mem_cat,h.mem,coreDom,h.diff,uniq]
      intro p m eq; subst p; exact m
    · rw [uniq,uniq_cat]
      have d := uniq_rev h.diff
      simp [mem_cat,mem_rev,h.mem,coreDom,d,uniq]
      intro p m eq; subst p; exact m
  · intro p
    split <;> cases p <;> simp [mem_cat,mem_rev,h.mem,coreDom,rowDom]

theorem succ_domain {i k : Nat} (P : Nat → Prop) :
    i<k ∧ P i ∨ i=k ∧ P k ↔ i<k+1 ∧ P i := by
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨by omega,b⟩
    · subst i; exact ⟨by omega,b⟩
  · rintro ⟨a,b⟩
    by_cases e : i=k
    · subst i; exact Or.inr ⟨rfl,b⟩
    · exact Or.inl ⟨by omega,b⟩

theorem through_enum (f : Formula) (x : Truth) (w : Choice) (k : Nat) :
    Enumeration (throughDom f w k) (through f x w k) := by
  induction k with
  | zero =>
    refine ⟨True.intro,?_⟩
    intro p; cases p <;> simp [through,throughDom] <;> omega
  | succ k ih =>
    have e := row_enum f x w k
    rw [through]
    constructor
    · rw [uniq_cat,uniq_cat]
      refine ⟨ih.diff,⟨e.diff,by simp [uniq],?_⟩,?_⟩
      · intro p a b
        simp at b; subst p
        rw [e.mem] at a
        exact a
      · intro p a b
        rw [ih.mem] at a
        rw [mem_cat,e.mem] at b
        cases p <;> simp [throughDom,rowDom] at a b <;> omega
    · intro p
      rw [mem_cat,mem_cat,ih.mem,e.mem]
      cases p <;> simp [throughDom,rowDom] <;> try omega
      · rename_i a b; exact succ_domain (fun i => b≤span f i)
      · rename_i a b; exact succ_domain (fun i => b<span f i)
      · rename_i a b; exact succ_domain (fun i => b<span f i)
      · rename_i b; exact succ_domain (fun i => b ∈ sites f i)

theorem ordered_enum (f : Formula) (x : Truth) (w : Choice) :
    Enumeration (orderDom f w) (ordered f x w) := by
  have h := through_enum f x w f.vars
  constructor
  · refine ⟨?_,h.diff⟩
    intro m
    have e := (h.mem _).mp m
    simp [throughDom] at e
  · intro p
    rw [ordered,List.mem_cons,h.mem]
    cases p <;> simp [orderDom,live,throughDom] <;> omega

#print axioms ordered_enum
end LoopLock.Sparse

namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

variable {f : Formula} {x : Truth} {w : Choice} {j : Nat}

theorem chosen_mem (a : allowed f x w) {k : Nat} :
    k<f.clauses ∧ w k<f.vars ↔ orderDom f w (C k) := by
  constructor
  · rintro ⟨hk,hw⟩; exact ⟨hw,has_site hk (a _ hk hw)⟩
  · rintro ⟨hw,h⟩; exact ⟨(sites_mem.mp h).1,hw⟩

theorem full_enum (a : allowed f x w) (every : ∀ k, k<f.clauses → w k<f.vars) :
    Enumeration (live f) (ordered f x w) := by
  have h := ordered_enum f x w
  refine ⟨h.diff,?_⟩
  intro p
  rw [h.mem]
  cases p <;> try exact Iff.rfl
  next k =>
    rw [←chosen_mem a]
    exact ⟨And.left,fun m => ⟨m,every _ m⟩⟩

structure Almost (f : Formula) (x : Truth) (w : Choice) (j : Nat) : Prop where
  good : allowed f x w
  legal : j<f.clauses
  missed : f.vars≤w j
  others : ∀ k, k<f.clauses → k≠j → w k<f.vars

def fallback (f : Formula) (x : Truth) (w : Choice) (j : Nat) : List Node :=
  ordered f x w ++ [C j]

theorem fallback_enum (g : Almost f x w j) :
    Enumeration (live f) (fallback f x w j) := by
  have h := ordered_enum f x w
  rw [fallback]
  constructor
  · refine uniq_cat.mpr ⟨h.diff,by simp [uniq],?_⟩
    intro p a b
    simp at b; subst p
    rw [h.mem,←chosen_mem g.good] at a
    exact Nat.not_lt_of_le g.missed a.2
  · intro p
    rw [mem_cat,h.mem]
    cases p <;> try simp only [List.mem_cons,List.not_mem_nil,or_false]
    all_goals try exact Iff.rfl
    next k =>
      rw [←chosen_mem g.good]
      simp only [Node.C.injEq,live]
      constructor
      · rintro (⟨m,_⟩|e)
        · exact m
        · subst k; exact g.legal
      · intro m
        by_cases e : k=j
        · exact Or.inr e
        · exact Or.inl ⟨m,g.others k m e⟩

#print axioms fallback_enum
#print axioms full_enum
end LoopLock.Sparse
