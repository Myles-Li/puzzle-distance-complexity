-- SPDX-License-Identifier: MIT
-- 列表先后关系，以及确定性路径在终止前不能重复访问同一输入。
import MDFWide
namespace MDFlow
open MDScene DirectedTRVB
variable {A T C X : Type} {x y i : A} {a b c : List A}

theorem before_cons : Before x y (i::a) ↔ (i=x ∧ y∈a) ∨ Before x y a := by
  constructor
  · rintro ⟨l,r,e,m⟩
    cases l with
    | nil =>
      have h := List.cons.inj e
      exact Or.inl ⟨h.1,h.2.symm ▸ m⟩
    | cons j l =>
      have h := List.cons.inj e
      exact Or.inr ⟨l,r,h.2,m⟩
  · rintro (⟨e,m⟩|⟨l,r,e,m⟩)
    · subst i; exact ⟨[],a,rfl,m⟩
    · exact ⟨i::l,r,congrArg (List.cons i) e,m⟩

theorem Before.first (h : Before x y a) : x∈a := by
  obtain ⟨l,r,e,_⟩ := h
  rw [e]
  exact mem_plus.mpr (Or.inr (List.mem_cons_self _ _))

theorem Before.second (h : Before x y a) : y∈a := by
  obtain ⟨l,r,e,m⟩ := h
  rw [e]
  exact mem_plus.mpr (Or.inr (List.mem_cons_of_mem _ m))

theorem Before.left (h : Before x y a) (b : List A) : Before x y (b++a) := by
  obtain ⟨l,r,e,m⟩ := h
  exact ⟨b++l,r,by rw [e,List.append_assoc],m⟩

theorem Before.right (h : Before x y a) (b : List A) : Before x y (a++b) := by
  obtain ⟨l,r,e,m⟩ := h
  exact ⟨l,r++b,by rw [e,List.append_assoc];rfl,mem_plus.mpr (Or.inl m)⟩

theorem Before.join (l : x∈a) (r : y∈b) : Before x y (a++b) := by
  induction a with
  | nil => contradiction
  | cons i a ih =>
    rcases List.mem_cons.mp l with e|m
    · subst i; exact ⟨[],a++b,rfl,mem_plus.mpr (Or.inr r)⟩
    · exact before_cons.mpr (Or.inr (ih m))

theorem Before.asymm (h : Before x y a) (d : Apart a) : ¬Before y x a := by
  induction a with
  | nil => exact fun _ => nomatch h.first
  | cons i a ih =>
    intro k
    rcases before_cons.mp h with ⟨e,_⟩|hh
    · subst i
      exact d.1 ((before_cons.mp k).elim And.right Before.second)
    rcases before_cons.mp k with ⟨e,_⟩|kk
    · subst i; exact d.1 hh.second
    exact ih hh d.2 kk

variable {w : Wire T C} {ρ : T → Bool} {u : Wide T C X → Wide T C X}
  {p : Wide T C X} {xs ys : List (Mark T C X)}

theorem WideRun.unique (h : WideRun u ρ p xs) (g : WideRun u ρ p ys) : xs=ys := by
  induction h generalizing ys with
  | stop e =>
    cases g with
    | stop => rfl
    | step f _ => rw [e] at f; contradiction
  | step e _ ih =>
    cases g with
    | stop f => rw [f] at e; contradiction
    | step f tail =>
      have k := Option.some.inj (e.symm.trans f)
      subst_vars
      exact congrArg (List.cons _) (ih tail)

theorem WideRun.after (h : WideRun u ρ p xs) {j : Mark T C X} (m : j∈xs) :
    ∃ ys, WideRun u ρ (some (wideOut ρ j)) ys ∧ ys.length<xs.length := by
  induction h with
  | stop => contradiction
  | @step p i xs e tail ih =>
    rcases List.mem_cons.mp m with eq|t
    · subst i; exact ⟨xs,tail,Nat.lt_succ_self _⟩
    obtain ⟨ys,r,l⟩ := ih t
    exact ⟨ys,r,Nat.lt.step l⟩

theorem WideRun.fresh (h : WideRun u ρ p xs) : Fresh xs := by
  induction h with
  | stop => trivial
  | @step _ _ _ _ tail ih =>
    refine ⟨?_,ih⟩
    intro m
    obtain ⟨ys,g,l⟩ := tail.after m
    rw [g.unique tail] at l
    exact Nat.lt_irrefl _ l

theorem erase_mem {i : Port T C} : i∈erase xs ↔ Sum.inl i∈xs := by
  induction xs with
  | nil => simp [erase]
  | cons j xs ih => cases j <;> simp [erase,ih]

theorem erase_before {i j : Port T C} :
    Before i j (erase xs) ↔ Before (Sum.inl i) (Sum.inl j) xs := by
  induction xs with
  | nil => exact iff_of_false (fun h => nomatch h.first) (fun h => nomatch h.first)
  | cons x xs ih =>
    cases x with
    | inl i => simp [erase,before_cons,erase_mem,ih]
    | inr x => simp [erase,before_cons,ih]

theorem erase_apart (h : Fresh xs) : Apart (erase xs) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    cases i with
    | inl i => exact ⟨fun m => h.1 (erase_mem.mp m),ih h.2⟩
    | inr z => exact ih h.2

end MDFlow
