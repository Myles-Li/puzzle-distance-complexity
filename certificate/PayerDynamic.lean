-- SPDX-License-Identifier: MIT
-- 各盘允许独立选择重叠模式和逐轴整数权重，不要求随盘选择的总估价一致。
-- 固定当前盘的那一份组表，将前缀的真实花费接到同一份表的剩余估价上。
import PayerDB
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.AStar.Early
namespace Geo.Axis
variable {n k a b L r N D : Nat} {S x u : Normal n} {H : Normal n → Nat}

theorem db_extend (path : Walk (RealEdge n) x a u)
    (endpath : Walk (RealEdge n) u k (rowGoal n))
    {groups : List (Group (Number n))} (paid : Allocated groups b L) :
    total (groups.map (db n x))≤L*a+total (groups.map (db n u)) := by
  obtain ⟨v,nv,left⟩ := path_wallet (simulate n) path
  obtain ⟨w,_,right⟩ := path_wallet (simulate n) endpath
  let pay := fun g : Group (Number n) => cost g.price (v.map (forget g.labels))
  have local_le (g : Group (Number n)) : db n x g≤pay g+db n u g := by
    let f := fun m => ∃ w,Charged (rule n g.labels) (project g.labels u) w
      (project g.labels (rowGoal n)) ∧ cost g.price w=m
    obtain ⟨suffix,run,bill⟩ := (minimum_spec (P:=f) ⟨_,_,right g.labels,rfl⟩).1
    apply minimum_le
    refine ⟨_,(left g.labels).join run,?_⟩
    change cost g.price suffix=db n u g at bill
    rw [← bill]
    dsimp only [pay]
    generalize v.map (forget g.labels)=t
    induction t with
    | nil => simp [cost,total]
    | cons e t ih => rw [List.cons_append,cost_cons,ih,cost_cons,Nat.add_assoc]
  have le := total_mono (db n x) (fun g => pay g+db n u g) groups (fun g _ => local_le g)
  rw [total_add] at le
  have cap := allocations groups v L paid.2
  rw [nv] at cap
  exact Nat.le_trans le (Nat.add_le_add_right cap _)

-- 候选估价只需在当前盘受某个模式组合控制，并在距终盘一步处收足一单位。
def Eligible (n b L : Nat) (H : Normal n → Nat) (allowed : Group (Number n) → Prop) :=
  Last (RealEdge n) (rowGoal n) H L ∧
    ∀ x, ∃ gs, Allocated gs b L ∧ (∀ g∈gs, allowed g) ∧
      H x≤max (L*score n x) (total (gs.map (db n x)))

variable {allowed : Group (Number n) → Prop}

theorem Eligible.adm (ok : Eligible n b L H allowed) :
    Admissible (RealEdge n) H L (rowGoal n) := by
  intro x d path
  obtain ⟨gs,pay,_,le⟩ := ok.2 x
  obtain ⟨w,len,act⟩ := path_wallet (simulate n) path
  have sum := weighted_le (common_covers act b) gs pay
  rw [len] at sum
  exact Nat.le_trans le (Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ (score_le path),sum⟩)

def Weak (n b L : Nat) (u : Normal n) (allowed : Group (Number n) → Prop) :=
  ∀ gs, Allocated gs b L → (∀ g∈gs, allowed g) →
    total (gs.map (db n u))≤L*score n u

theorem Eligible.follow (ok : Eligible n b L H allowed)
    (bound : Weak n b L u allowed) (some : Walk (RealEdge n) u k (rowGoal n))
    (path : Walk (RealEdge n) x a u) : H x≤L*(a+score n u) := by
  obtain ⟨gs,pay,free,le⟩ := ok.2 x
  apply Nat.le_trans le
  apply Nat.max_le.mpr
  constructor
  · apply Nat.mul_le_mul_left
    have step : score n x≤score n u+a :=
      md_walk (clean_labels n) (complete_labels n) path (rowGoal n)
    omega
  rw [Nat.mul_add]
  exact Nat.le_trans (db_extend path some pay) (Nat.add_le_add_left (bound gs pay free) _)

theorem strict_to (path : Walk (RealEdge n) S a x) (tail : Walk (RealEdge n) x k u)
    (cheap : ∀ y m, Walk (RealEdge n) y m u → H y≤L*(m+score n u))
    (small : a+k+score n u<D) (pos : 0<L) :
    Strict (RealEdge n) H L D S a x := by
  induction path generalizing k with
  | root =>
    apply Strict.root
    exact Nat.lt_of_le_of_lt (cheap _ _ tail)
      (Nat.mul_lt_mul_of_pos_left (by omega) pos)
  | @snoc g v x _ e ih =>
    have step : Walk (RealEdge n) v 1 x := .snoc .root e
    refine .snoc (ih (step.join tail) (by omega)) e ?_
    have le := Nat.add_le_add_left (cheap _ _ tail) (L*(g+1))
    rw [←Nat.mul_add] at le
    exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left (by omega) pos)

theorem weak_route (ok : Eligible n b L H allowed) (bound : Weak n b L u allowed)
    (pos : 0<L) (route : Route n S u) :
    ∃ a, Strict (RealEdge n) H L (score n S+2) S a u := by
  obtain ⟨a,path,price⟩ := route.2.2.2.2
  have cheap := fun y m (p : Walk (RealEdge n) y m u) =>
    ok.follow bound route.2.2.2.1.1 p
  exact ⟨_,strict_to path .root cheap (by omega) pos⟩

theorem many_forced (data : Family n k N r S) (more : 0<N)
    (small : b<k) (pos : 0<L) (ok : Eligible n b L H Unpaid) :
    Forced n N L (score n S+2) S H := by
  have away := data.away
  obtain ⟨_,optimal,id,out,distinct,inj,hit⟩ := data
  apply force_strict more pos away optimal ok.adm ok.1 out inj
  intro i
  obtain ⟨route,_,ports⟩ := hit i
  have weak : Weak n b L (out i) Unpaid := Many.allocated ⟨id,distinct,ports⟩ small
  exact weak_route ok weak pos route

abbrev Plans (n : Nat) := Normal n → List (Group (Number n))
noncomputable def estimate (n L : Nat) (plan : Plans n) (x : Normal n) :=
  max (L*score n x) (total ((plan x).map (db n x)))

theorem estimate_ok (plan : Plans n) (ok : ∀ x, Allocated (plan x) b L)
    (valid : ∀ x,∀ g∈plan x,allowed g) :
    Eligible n b L (estimate n L plan) allowed := by
  refine ⟨?_,fun x => ⟨_,ok x,valid x,Nat.le_refl _⟩⟩
  intro x _ e
  have path : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  obtain ⟨w,len,act⟩ := path_wallet (simulate n) path
  have sum := weighted_le (common_covers act b) (plan x) (ok x)
  rw [len,Nat.mul_one] at sum
  rw [estimate,score_positive _ e,Nat.mul_one]
  exact Nat.max_eq_left sum

#print axioms db_extend
#print axioms Eligible.adm
#print axioms Eligible.follow
#print axioms strict_to
#print axioms weak_route
#print axioms many_forced
#print axioms estimate_ok

-- MARKER
end Geo.Axis
