-- SPDX-License-Identifier: MIT
-- 每次查询可独立选择任意重叠模式，并分别为每张牌以及匿名类别的四个方向定价。
import PayerWindCaps
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Wind
open Axis
variable {n b r m L : Nat} {x : Normal n} {w : List (Full (Number n))}
    {u : List (Real n)} {f : Bool → Nat}

structure GroupD (n : Nat) where
  pattern : List (Number n)
  price : Face n → Nat

def rate {n : Nat} (g : GroupD n) (a : Real n) := g.price (erase g.pattern a)

def Paid {n : Nat} (groups : List (GroupD n)) (b L : Nat) (f : Bool → Nat) :=
  (∀ g,g∈groups → g.pattern.length≤b ∧ Distinct g.pattern) ∧
  ∀ a,total (groups.map (fun g => rate g a))≤L*f a.1.2

noncomputable def lookup {n : Nat} (x : Normal n) (g : GroupD n) :=
  minimum (fun m => ∃ l,Charged (ruleD n g.pattern) (project g.pattern x) l
    (project g.pattern (rowGoal n)) ∧ cost g.price l=m)
noncomputable def combined {n : Nat} (x : Normal n) (groups : List (GroupD n)) :=
  total (groups.map (lookup x))

def flat (_ : Bool) : Nat := 1
def only (d e : Bool) : Nat := if e=d then 1 else 0

theorem charge (groups : List (GroupD n)) (paid : Paid groups b L f) (u : List (Real n)) :
    total (groups.map (fun g => cost g.price (u.map (erase g.pattern))))≤
      L*cost (fun a : Full (Number n) => f a.2) (u.map Prod.fst) := by
  induction u with
  | nil =>
    change total (groups.map (fun _ => 0)) ≤ L*0
    rw [total_zero,Nat.mul_zero]
    exact Nat.le_refl _
  | cons a u ih =>
    simp only [List.map_cons,cost_cons]
    rw [total_add,Nat.mul_add]
    exact Nat.add_le_add (paid.2 a) ih

theorem weighted (cover : Covered n b x u) (groups : List (GroupD n)) (paid : Paid groups b L f) :
    combined x groups≤L*cost (fun a : Full (Number n) => f a.2) (u.map Prod.fst) := by
  refine Nat.le_trans (total_mono _ _ groups ?_) (charge groups paid u)
  intro g inside
  obtain ⟨size,clean⟩ := paid.1 g inside
  obtain ⟨l,path,bound⟩ := cover g.pattern size clean
  exact Nat.le_trans (minimum_le ⟨l,path,rfl⟩) (cost_counts g.price _ _ bound)

theorem combined_flat (ok : Permitted n b r x m) (groups : List (GroupD n))
    (paid : Paid groups b L flat) : combined x groups≤L*m := by
  obtain ⟨u,cover,len⟩ := Wind.wallet ok
  have all (w : List (Full (Number n))) : cost (fun a => flat a.2) w=w.length := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [cost_cons,ih,List.length_cons,Nat.add_comm];rfl
  have upper := weighted cover groups paid
  rw [all,List.length_map,len] at upper
  exact upper

theorem combined_only (paths : Covers project (rule n) b x (rowGoal n) w) (exam : Exams n r x w)
    (d : Bool) (groups : List (GroupD n)) (paid : Paid groups b L (only d)) :
    combined x groups≤L*axisCount d w := by
  obtain ⟨u,cover,pay⟩ := orient paths exam
  have part (w : List (Full (Number n))) : cost (fun a => only d a.2) w=axisCount d w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [cost_cons,ih,axisCount];rfl
  have upper := weighted cover groups paid
  rw [part,axis_same pay] at upper
  exact upper

abbrev Plan (n : Nat) := Normal n → List (GroupD n)
abbrev Pick (n : Nat) := Normal n → Bool → List (GroupD n)
noncomputable def priced (n L : Nat) (plan : Plan n) (x : Normal n) :=
  max (L*score n x) (combined x (plan x))
noncomputable def perAxis (n L : Nat) (pick : Pick n) (guard : Picks n) (x : Normal n) (d : Bool) :=
  max (eachSide n L x d (fun _ _ => []) guard) (combined x (pick x d))
noncomputable def aggregate (n L : Nat) (plan : Plan n) (pick : Pick n) (guard : Picks n)
    (x : Normal n) :=
  max (priced n L plan x) (perAxis n L pick guard x true+perAxis n L pick guard x false)

theorem checker {H : Normal n → Nat} (low : ∀ x,L*score n x≤H x)
    (high : ∀ x k,Permitted n b r x k → H x≤L*k) : Checkable n b r L H := by
  refine ⟨?_,high⟩
  intro x _ e
  have p : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  have left := low x
  have right := high x 1 (paid_walk p b r)
  rw [score_positive x e,Nat.mul_one] at left
  rw [Nat.mul_one] at right
  exact Nat.le_antisymm right left

theorem priced_check (r : Nat) (plan : Plan n) (pay : ∀ x,Paid (plan x) b L flat) :
    Checkable n b r L (priced n L plan) := by
  apply checker (fun _ => Nat.le_max_left _ _)
  intro x k ok
  exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left L ok.1,combined_flat ok _ (pay x)⟩

theorem aggregate_check (hb : 2≤b) (plan : Plan n) (pick : Pick n) (guard : Picks n)
    (pay : ∀ x,Paid (plan x) b L flat) (side : ∀ x d,Paid (pick x d) b L (only d))
    (small : ∀ x d,(guard x d).length≤r) : Checkable n b r L (aggregate n L plan pick guard) := by
  apply checker (fun _ => Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  intro x k ok
  refine Nat.max_le.mpr ⟨(priced_check r plan pay).2 x _ ok,?_⟩
  obtain ⟨_,w,rfl,cover,inv,exam⟩ := ok
  have nil (_x : Normal n) (d : Bool) : AxisPrice ([] : List (Group (Number n))) d b L :=
    ⟨fun _ impossible => False.elim (by contradiction),fun _ => Nat.zero_le _⟩
  have h (d) : perAxis n L pick guard x d ≤ L*axisCount d w :=
    Nat.max_le.mpr ⟨eachSide_le hb _ guard nil small cover inv exam d,
      combined_only cover exam d _ (side x d)⟩
  rw [←both_axes w,Nat.mul_add]
  exact Nat.add_le_add (h true) (h false)

#print axioms charge
#print axioms weighted
#print axioms combined_flat
#print axioms combined_only
#print axioms priced_check
#print axioms aggregate_check
end Geo.Wind
