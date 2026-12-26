-- SPDX-License-Identifier: MIT
-- 每一方向可有负价，只要求同类正反两次的合价非负。
-- 在给定投影端点之间，有向价与对称价的差是常数，两者有完全相同的最小路。
import PayerSignedTotals
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000

structure Offer (n : Nat) where
  pattern : List (Number n)
  price : Face n → Int

variable {n b r L : Nat} {x : Normal n} {g : Offer n} {u : List (Real n)}
  {P : List (Number n)} {l : List (Face n)}

def Stable (g : Offer n) := ∀ a, 0≤g.price (a,true)+g.price (a,false)
def mirror (g : Offer n) : Group (Number n) :=
  ⟨g.pattern,fun a => (g.price (a,true)+g.price (a,false)).toNat⟩

def wind (g : Offer n) (z : Face n) := g.price z-g.price (z.1,!z.2)
def toll (g : Offer n) (z : Real n) := g.price (erase g.pattern z)
def turn (g : Offer n) (z : Real n) := wind g (erase g.pattern z)

abbrev Road (x : Normal n) (P : List (Number n)) (l : List (Face n)) :=
  Charged (ruleD n P) (project P x) l (project P (rowGoal n))
noncomputable abbrev bill (x : Normal n) (j : Group (Number n)) :=
  projected project (rule n) x (rowGoal n) j
def Least (x : Normal n) (g : Offer n) (z : Int) :=
  (∃ l,Road x g.pattern l ∧ tot g.price l=z) ∧ ∀ l,Road x g.pattern l → z≤tot g.price l
noncomputable def signed (x : Normal n) (g : Offer n) : Int :=
  @dite Int (∃ z, Least x g z) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

theorem signed_spec {z : Int} (best : Least x g z) : signed x g=z := by
  unfold signed
  have h : ∃ z, Least x g z := ⟨_,best⟩
  rw [dif_pos h]
  have value := Classical.choose_spec h
  obtain ⟨m,p,rfl⟩ := best.1
  obtain ⟨l,q,e⟩ := value.1
  exact Int.le_antisymm (value.2 m p) (e ▸ best.2 l q)

theorem row (g : Offer n) (stable : Stable g) (l : List (Face n)) :
    2*tot g.price l=(cost (mirror g).price (l.map Prod.fst) : Int)+tot (wind g) l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [tot,List.map_cons,cost_cons,Int.ofNat_add,tot]
    have eq : ((mirror g).price z.1 : Int)=g.price (z.1,true)+g.price (z.1,false) :=
      Int.toNat_of_nonneg (stable _)
    rw [eq]
    obtain ⟨a,b⟩ := z
    cases b <;> simp only [wind,Bool.not_true,Bool.not_false] <;> omega

theorem split (active : Actual n x u) (clean : Distinct g.pattern)
    (stable : Stable g) (path : Road x g.pattern l) :
    2*tot g.price l=(cost (mirror g).price (l.map Prod.fst) : Int)+tot (turn g) u := by
  rw [row g stable]
  have agree (q) : balance q l=balance q (u.map (erase g.pattern)) :=
    (net path clean q).trans (active _ clean q).symm
  rw [skew l _ (wind g) (by intro q; simp [wind];omega) agree,mapped]
  rfl

theorem strip {s t : View n P} (path : Charged (ruleD n P) s l t) :
    Charged (rule n P) s (l.map Prod.fst) t := by
  induction path with
  | root => exact .root
  | snoc _ e ih => rw [List.map_append]; exact .snoc ih e.1

theorem witness (j : Group (Number n)) (some : ∃ l,Road x j.labels l) :
    ∃ l,Road x j.labels l ∧ cost j.price (l.map Prod.fst)=bill x j ∧
    ∀ l,Road x j.labels l → bill x j≤cost j.price (l.map Prod.fst) := by
  obtain ⟨v,p⟩ := some
  have h := minimum_spec (P:=fun k => ∃ t,Charged (rule n j.labels) (project j.labels x) t
    (project j.labels (rowGoal n)) ∧ cost j.price t=k) ⟨_,_,strip p,rfl⟩
  obtain ⟨t,path,eq⟩ := h.1
  obtain ⟨l,flat,forward⟩ := oriented path
  exact ⟨l,forward,by rw [flat]; exact eq,fun z proof => h.2 _ ⟨_,strip proof,rfl⟩⟩

theorem reflect (active : Actual n x u) (clean : Distinct g.pattern)
    (stable : Stable g) (some : ∃ l,Road x g.pattern l) :
    Least x g (signed x g) ∧
    2*signed x g=(bill x (mirror g) : Int)+tot (turn g) u := by
  obtain ⟨l,p,eq,opt⟩ := witness (mirror g) some
  have left := split active clean stable p
  rw [eq] at left
  have best : Least x g (tot g.price l) := by
    refine ⟨⟨l,p,rfl⟩,?_⟩
    intro m q
    have right := split active clean stable q
    have := opt m q
    omega
  rw [signed_spec best]
  exact ⟨best,left⟩

#print axioms split
#print axioms witness
#print axioms reflect
end Geo.Drift
