-- SPDX-License-Identifier: MIT
-- 以格块为单位枚举 U 形原线。出端向下，横线沿指定方向，入端向上。
import MDEnds
namespace MDGrid
open MDScene DirectedTRVB
variable {A T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def series (rev : Bool) (f : Nat → A) : Nat → List A
  | 0 => []
  | n+1 => if rev then f n :: series rev f n else series rev f n ++ [f n]

theorem in_series {a : A} {rev : Bool} {f : Nat → A} {n : Nat} :
    a ∈ series rev f n ↔ ∃ i, i<n ∧ f i=a := by
  induction n with
  | zero => simp [series]; intro; omega
  | succ n ih =>
    have m : a ∈ series rev f (n+1) ↔ a=f n ∨ a ∈ series rev f n := by
      cases rev <;> simp [series,mem_plus,or_comm]
    rw [m,ih]
    constructor
    · rintro (rfl|⟨i,l,e⟩)
      · exact ⟨n,by omega,rfl⟩
      exact ⟨i,by omega,e⟩
    rintro ⟨i,l,rfl⟩
    by_cases h : i=n
    · exact .inl (congrArg f h)
    exact .inr ⟨i,by omega,rfl⟩

theorem clean_series {rev : Bool} {f : Nat → A} (one : ∀ i j, f i=f j → i=j)
    (n : Nat) : Apart (series rev f n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have ne : f n ∉ series rev f n := by
      intro m
      obtain ⟨i,l,e⟩ := in_series.mp m
      exact Nat.ne_of_lt l (one _ _ e)
    rw [series]
    split
    · exact ⟨ne,ih⟩
    apply apart_join ih (by simp [Apart])
    intro x m h
    have eq : x=f n := by simpa using h
    exact ne (eq ▸ m)

def leftmost (e : Pin T C) := if west N e then col N e false else col N e true
def span (e : Pin T C) := if west N e then col N e true-col N e false-1
    else col N e false-col N e true-1
def stripe (e : Pin T C) (i : Nat) := Rail.h e (leftmost N e + i + 1)
def spine (e : Pin T C) := series (west N e) (stripe N e) (span N e)
def leg (e : Pin T C) (b : Bool) := series (!b) (Rail.v e b) (row N e+1)
def course (e : Pin T C) := leg N e true ++ (spine N e ++ leg N e false)

theorem left_edge (e : Pin T C) :
    if west N e then
      col N e false=leftmost N e ∧ col N e true=leftmost N e+span N e+1
    else col N e true=leftmost N e ∧ col N e false=leftmost N e+span N e+1 := by
  have := span_ne N e
  simp only [leftmost,span,west,decide_eq_true_eq]
  split <;> constructor <;> omega

theorem leg_mem {e : Pin T C} {b} {a : Rail T C} :
    a ∈ leg N e b ↔ ∃ i, i ≤ row N e ∧ Rail.v e b i=a := by
  simp only [leg,in_series,Nat.lt_succ_iff]

theorem spine_mem {e : Pin T C} {a : Rail T C} :
    a ∈ spine N e ↔ ∃ i, between (col N e true) i (col N e false) ∧ Rail.h e i=a := by
  rw [spine,in_series]
  constructor
  · rintro ⟨i,m,rfl⟩
    refine ⟨_,?_,rfl⟩
    unfold between leftmost
    simp only [span,west,decide_eq_true_eq] at m ⊢
    split at m <;> split <;> omega
  rintro ⟨i,h,rfl⟩
  refine ⟨i-leftmost N e-1,?_,?_⟩
  · unfold between at h
    simp only [span,leftmost,west,decide_eq_true_eq]
    split <;> omega
  unfold stripe
  exact congrArg (Rail.h e) (by unfold between at h; simp only [leftmost,west,decide_eq_true_eq]; split <;> omega)

theorem in_course {e : Pin T C} {a : Rail T C} :
    a ∈ course N e ↔ a.owner=e ∧ Rail.Legal N a := by
  rw [course,mem_cat,mem_cat,leg_mem,spine_mem,leg_mem]
  constructor
  · rintro (⟨i,k,rfl⟩ | ⟨i,k,rfl⟩ | ⟨i,k,rfl⟩) <;> exact ⟨rfl,k⟩
  cases a with
  | v x b i =>
    rintro ⟨e,k⟩
    change x = _ at e
    subst x
    cases b
    · exact .inr (.inr ⟨i,k,rfl⟩)
    exact .inl ⟨i,k,rfl⟩
  | h x i =>
    rintro ⟨e,k⟩
    change x = _ at e
    subst x
    exact .inr (.inl ⟨i,k,rfl⟩)

theorem course_clean (e : Pin T C) : Apart (course N e) := by
  have l (b : Bool) : Apart (leg N e b) :=
    clean_series (fun i j h => (Rail.v.inj h).2.2) _
  have f : Apart (spine N e) := by
    apply clean_series
    intro i j h
    have eq := (Rail.h.inj h).2
    omega
  refine apart_join (l true) (apart_join f (l false) ?_) ?_
  · intro x a b
    obtain ⟨_,_,rfl⟩ := (spine_mem N).mp a
    obtain ⟨_,_,h⟩ := (leg_mem N).mp b
    contradiction
  intro x a b
  obtain ⟨_,_,rfl⟩ := (leg_mem N).mp a
  rcases mem_cat.mp b with m|m
  · obtain ⟨_,_,h⟩ := (spine_mem N).mp m
    contradiction
  obtain ⟨_,_,h⟩ := (leg_mem N).mp m
  cases h

end MDGrid

