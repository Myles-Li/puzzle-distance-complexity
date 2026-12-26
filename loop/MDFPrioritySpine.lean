-- SPDX-License-Identifier: MIT
-- 先只展开变量门。此时三个根候选 A0、A1、B1 的相对顺序与全部选择门模式无关。
import MDFPriorityValid
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {A B : Type}

theorem gather_cat (f : A → List B) (xs ys : List A) :
    gather f (xs++ys)=gather f xs++gather f ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,gather,gather,ih,List.append_assoc]

theorem local_gather {xs : List A} {f g : A → List B}
    (h : ∀ i,i∈xs → f i=g i) : gather f xs=gather g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [gather,gather,h i (List.mem_cons_self _ _),ih (fun j m => h j (List.mem_cons_of_mem i m))]

variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)

def vars (x : V) := ρ (.inl x)
def core (v : V → Bool) : Gate V C → Bool
  | .inl x => v x
  | .inr _ => false

variable [DecidableEq V] [DecidableEq C]

def rootPart (v : V → Bool) :=
  chunk (core v) (fun t => S.program.code (some t))

def spine (v : V → Bool) := gather (rootPart S v) S.root

def child : Event V C → List (Event V C)
  | .tap (.inr s) i =>
    chunk ρ (fun t => emit S.program ρ 1 (S.program.code (some t))) (slot s i)
  | p => [p]

theorem variable_body (x : V) :
    gather (child S ρ) (S.program.code (some (.inl x)))=
      emit S.program ρ 2 (S.program.code (some (.inl x))) := by
  rw [emit]
  apply local_gather
  intro i m
  cases i with
  | tap t b =>
    cases t with
    | inl v => rw [S.tap_code] at m; cases m
    | inr s => rfl
  | back _ => rfl
  | clock _ _ => rfl

theorem root_body (p : Event V C) (h : p∈S.root) :
    gather (child S ρ) (rootPart S (vars ρ) p)=
      chunk ρ (fun t => emit S.program ρ 2 (S.program.code (some t))) p := by
  have v (x : V) (b : Bool) :
      gather (child S ρ) (rootPart S (vars ρ) (tap (.inl x) b))=
        chunk ρ (fun t => emit S.program ρ 2 (S.program.code (some t))) (tap (.inl x) b) := by
    by_cases m : ρ (.inl x)=b
    · simp [rootPart,chunk,core,vars,m,gather,gather_cat,child,variable_body]
    · simp [rootPart,chunk,core,vars,m,gather,child]
  simp only [Schema.root,mem_plus,S.mem_staff,S.mem_mid] at h
  rcases h with (⟨x,rfl⟩|⟨c,rfl⟩)|⟨x,rfl⟩
  · exact v x false
  · rfl
  · exact v x true

theorem rebuild :
    gather (child S ρ) (spine S (vars ρ))=S.word ρ := by
  unfold spine Schema.word
  generalize u : S.root=ys
  have g : ∀ p,p∈ys → p∈S.root := by rw [←u];exact fun _ m => m
  clear u
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    rw [gather,gather_cat,root_body S ρ p (g p (List.mem_cons_self _ _))]
    rw [ih (fun t m => g t (List.mem_cons_of_mem p m))]
    rfl

#print axioms rebuild
end MDFlow.Priority
