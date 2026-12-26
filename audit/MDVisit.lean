-- SPDX-License-Identifier: MIT
-- IDA* 实际深搜日志的逆像与下一阈值见证。记录必须来自根到当前帧的真实走法。
import MDTrail
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

open IDAStar
variable [DecidableEq X] {prune : Bool} {u v : Frame X}

def Visited (E : X → X → Prop) (s : X) (log : List (Frame X)) :=
  ∀ v∈log, Walk E s v.g v.x

def Boundary (E : X → X → Prop) (h : X → Nat) (s : X) (T : Nat) (cut : Option Nat) :=
  ∀ j, cut=some j → j≤max (h s) (T+2) ∧ ∃ g x, Walk E s g x ∧ j=g+h x

def Audit (E : X → X → Prop) (h : X → Nat) (s : X) (T : Nat) : Result X → Prop
  | .solved _ log => Visited E s log
  | .failed cut log => Visited E s log ∧ Boundary E h s T cut

theorem boundary_lower {a b : Option Nat}
    (p : Boundary E h s T a) (q : Boundary E h s T b) :
    Boundary E h s T (lower a b) := by
  intro j e
  cases a with
  | none => cases b <;> exact q j e
  | some i =>
    cases b with
    | none => exact p j e
    | some k =>
      change some (min i k)=some j at e
      by_cases le : i≤k
      · rw [Nat.min_eq_left le] at e
        exact p j e
      rw [Nat.min_eq_right (by omega : k≤i)] at e
      exact q j e

theorem Visited.append {a b : List (Frame X)}
    (p : Visited E s a) (q : Visited E s b) : Visited E s (a++b) := by
  intro z hz
  rcases (mem_both _ _ _).mp hz with hit|hit
  · exact p _ hit
  exact q _ hit

theorem audit_forest {f : Frame X → Result X} {l : List (Frame X)}
    (one : ∀ u∈l, Audit E h s T (f u)) :
    Audit E h s T (forest f l) := by
  induction l with
  | nil => exact ⟨by intro _ hv; contradiction,by intro j e; contradiction⟩
  | cons u us ih =>
    have first := one u (List.mem_cons_self _ _)
    have rest := ih (fun v hv => one _ (List.mem_cons_of_mem _ hv))
    rw [forest]
    cases a : f u with
    | solved v log =>
      rw [a] at first
      exact first
    | failed c log =>
      rw [a] at first
      obtain ⟨left,bound⟩ := first
      cases b : forest f us with
      | solved w r =>
        rw [b] at rest
        exact left.append rest
      | failed d r =>
        rw [b] at rest
        exact ⟨left.append rest.1,boundary_lower bound rest.2⟩

theorem boundary_one (p : Walk E s u.g u.x) (lim : key h 1 u≤max (h s) (T+2)) :
    Audit E h s T (.failed (some (key h 1 u)) []) := by
  refine ⟨by intro _ hv; contradiction,?_⟩
  rintro j e
  cases e
  exact ⟨lim,_,_,p,by simp [key]⟩

theorem audit_visit (enum : Enumerates E next) (step : UnitStep E h)
    (fuel : Nat) (p : Walk E s u.g u.x) (lim : key h 1 u≤max (h s) (T+2)) :
    Audit E h s T (visit next h 1 T t prune fuel u) := by
  induction fuel generalizing u with
  | zero => exact boundary_one p lim
  | succ fuel ih =>
    rw [visit]
    by_cases high : T<key h 1 u
    · rw [if_pos high]
      exact boundary_one p lim
    rw [if_neg high]
    split
    · exact (show Visited E s [] by intro _ hv; contradiction)
    have one : Visited E s [u] := by
      intro v hv
      simp at hv
      exact hv.symm ▸ p
    have sub : Audit E h s T
        (forest (visit next h 1 T t prune fuel) (sons next prune u)) := by
      apply audit_forest
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      have e := (enum _ _).mp (List.mem_filter.mp hy).1
      have := step e
      apply ih (u:=child u y) (.snoc p e)
      unfold key at high
      simp only [key,child]
      omega
    cases b : forest (visit next h 1 T t prune fuel) (sons next prune u) with
    | solved v log =>
      rw [b] at sub
      exact one.append sub
    | failed c log =>
      rw [b] at sub
      exact ⟨one.append sub.1,sub.2⟩

theorem audit_trial (enum : Enumerates E next) (step : UnitStep E h)
    (s t : X) (T : Nat) (prune : Bool) :
    Audit E h s T (trial next h 1 s t prune T) :=
  audit_visit enum step (u:=root s) (T+1) .root (by simp [key,root]; omega)

end OptimalSearch.MD
#print axioms OptimalSearch.MD.audit_trial
