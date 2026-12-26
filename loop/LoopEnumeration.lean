-- 检查正向拼出的顶点序不重复且无丢点，包括显式二段备选序。
import LoopConstruct
namespace LoopLock.SAT
open LoopLock Network Node

def bodyDom (w : Choice) (i k : Nat) : Node → Prop
  | G a b | A a b | B a b => a=i ∧ b<k
  | C b => w b=i ∧ b<k
  | _ => False

def partDom (w : Choice) (i k : Nat) : Node → Prop
  | G a b | A a b | B a b => a=i ∧ b=k
  | C b => w b=i ∧ b=k
  | _ => False

def coreDom (f : Formula) (w : Choice) (i : Nat) : Node → Prop
  | G a b => a=i ∧ b≤f.clauses+1
  | A a b | B a b => a=i ∧ b≤f.clauses
  | C b => w b=i ∧ b≤f.clauses
  | _ => False

def rowDom (f : Formula) (w : Choice) (i : Nat) : Node → Prop
  | G a b => a=i ∧ b≤f.clauses+1
  | A a b | B a b => a=i ∧ b≤f.clauses
  | C b => w b=i ∧ b≤f.clauses
  | L a | U a => a=i
  | _ => False

def throughDom (f : Formula) (w : Choice) (k : Nat) : Node → Prop
  | G a b => a<k ∧ b≤f.clauses+1
  | A a b | B a b => a<k ∧ b≤f.clauses
  | C b => w b<k ∧ b≤f.clauses
  | L a | U a => a<k
  | K a => 1≤a ∧ a≤k

def orderDom (f : Formula) (w : Choice) : Node → Prop
  | C b => w b≤f.vars ∧ b≤f.clauses
  | p => live f p

theorem part_enum (w : Choice) (i j : Nat) : Enumeration (partDom w i j) (piece w i j) := by
  constructor
  · unfold piece; split <;> simp [uniq]
  · intro p
    cases p <;> simp [partDom,piece] <;> split <;> simp_all
    intro m eq
    subst j
    contradiction

theorem body_enum (w : Choice) (i k : Nat) :
    Enumeration (bodyDom w i k) (body w i k) := by
  induction k with
  | zero =>
    refine ⟨True.intro,?_⟩
    intro p; cases p <;> simp [body,bodyDom] <;> omega
  | succ k ih =>
    have e := part_enum w i k
    rw [body]
    constructor
    · refine uniq_cat.mpr ⟨ih.diff,e.diff,?_⟩
      intro p a b
      rw [ih.mem] at a
      rw [e.mem] at b
      cases p <;> simp [bodyDom,partDom] at a b <;> omega
    · intro p
      rw [mem_cat,ih.mem,e.mem]
      cases p <;> simp [bodyDom,partDom] <;> omega

theorem core_enum (f : Formula) (w : Choice) (i : Nat) :
    Enumeration (coreDom f w i) (core f w i) := by
  have h := body_enum w i (f.clauses+1)
  constructor
  · refine uniq_cat.mpr ⟨h.diff,by simp [uniq],?_⟩
    intro p a b
    rw [h.mem] at a
    simp at b
    subst p; simp [bodyDom] at a
  · intro p
    rw [core,mem_cat,h.mem]
    cases p <;> simp [bodyDom,coreDom] <;> omega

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
      cases p <;> simp [throughDom,rowDom] <;> omega

theorem ordered_enum (f : Formula) (x : Truth) (w : Choice) :
    Enumeration (orderDom f w) (ordered f x w) := by
  have h := through_enum f x w (f.vars+1)
  constructor
  · refine ⟨?_,h.diff⟩
    intro m
    have e := (h.mem _).mp m
    simp [throughDom] at e
  · intro p
    rw [ordered,List.mem_cons,h.mem]
    cases p <;> simp [orderDom,live,throughDom] <;> omega

#print axioms ordered_enum
end LoopLock.SAT

namespace LoopLock.SAT
open LoopLock Network Node

theorem fallback_enum (f : Formula) : Enumeration (live f) (fallback f) := by
  have h := ordered_enum f allTrue (skipLast f)
  rw [fallback]
  constructor
  · refine uniq_cat.mpr ⟨h.diff,by simp [uniq],?_⟩
    intro p a b
    simp at b; subst p
    rw [h.mem] at a
    simp [orderDom,skipLast] at a
    omega
  · intro p
    rw [mem_cat,h.mem]
    cases p <;> simp [orderDom,live,skipLast] <;> split <;> omega

theorem full_enum {f : Formula} (x : Truth) {w : Choice}
    (every : ∀ j, j≤f.clauses → w j≤f.vars) :
    Enumeration (live f) (ordered f x w) := by
  have h := ordered_enum f x w
  refine ⟨h.diff,?_⟩
  intro p
  rw [h.mem]
  cases p <;> simp [orderDom,live]
  exact every _

theorem body_skip_len (f : Formula) {i k : Nat} (hi : i≤f.vars) (hk : k≤f.clauses+1) :
    (body (skipLast f) i k).length =
      3*k+(if i=f.vars then min k f.clauses else 0) := by
  induction k with
  | zero => simp [body]
  | succ k ih =>
    rw [body,List.length_append,ih (by omega),piece]
    by_cases a : i=f.vars
    · subst i
      by_cases b : k=f.clauses
      · subst k; simp [skipLast,show f.vars+1≠f.vars by omega]; omega
      · simp [skipLast,b]; omega
    · have ne : skipLast f k≠i := by unfold skipLast; split <;> omega
      rw [if_neg ne,if_neg a,if_neg a]; simp; omega

theorem row_skip_len (f : Formula) {i : Nat} (hi : i≤f.vars) :
    (row f allTrue (skipLast f) i).length =
      3*(f.clauses+1)+3+(if i=f.vars then f.clauses else 0) := by
  simp only [row,allTrue,if_true,List.length_cons,List.length_append,core,
    body_skip_len f hi (Nat.le_refl _),List.length_nil]
  split <;> omega

theorem through_skip_len (f : Formula) {k : Nat} (hk : k≤f.vars+1) :
    (through f allTrue (skipLast f) k).length =
      k*(3*(f.clauses+1)+4)+(if k=f.vars+1 then f.clauses else 0) := by
  induction k with
  | zero => simp [through]
  | succ k ih =>
    rw [through,List.length_append,List.length_append,ih (by omega),
      row_skip_len f (by omega),Nat.succ_mul k _]
    simp only [List.length_cons,List.length_nil]
    split <;> split <;> split <;> omega

def countD (f : Formula) : Nat :=
  (f.vars+1)*(3*(f.clauses+1)+4)+f.clauses+2

theorem fallback_len (f : Formula) : (fallback f).length=countD f := by
  rw [fallback,ordered,List.length_append,List.length_cons,through_skip_len f (Nat.le_refl _)]
  simp only [countD,List.length_cons,List.length_nil,if_true]

#print axioms fallback_enum
#print axioms fallback_len
end LoopLock.SAT
