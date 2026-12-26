-- SPDX-License-Identifier: MIT
-- 有向预算与原逐轴预算等强。在给定端点时，匿名步也有确定的有向差。
import PayerWindPath
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Wind
open Axis
variable {n b r m : Nat} {x : Normal n} {w : List (Full (Number n))}

def Covered (n b : Nat) (x : Normal n) (u : List (Real n)) :=
  ∀ P,P.length≤b → Distinct P →
    ∃ l, Charged (ruleD n P) (project P x) l (project P (rowGoal n)) ∧
      ∀ a,count a l≤count a (u.map (erase P))

theorem split_count {T : Type} [DecidableEq T] (a : T) (l : List (D T)) :
    count a (l.map Prod.fst)=count (a,true) l+count (a,false) l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,c⟩ := z
    rw [List.map_cons,count,ih]
    cases c <;> by_cases eq : a=b <;> simp [count,eq] <;> omega

theorem halve {T : Type} [DecidableEq T] (a : T) (l m : List (D T))
    (same : balance a l=balance a m)
    (amount : count a (l.map Prod.fst)≤count a (m.map Prod.fst)) (b : Bool) :
    count (a,b) l≤count (a,b) m := by
  rw [split_count,split_count] at amount
  unfold balance at same
  cases b <;> omega

theorem collapse (P : List (Number n)) (u : List (Real n)) :
    (u.map (erase P)).map Prod.fst=(u.map Prod.fst).map (forget P) := by
  rw [List.map_map,List.map_map]
  rfl

theorem orient (ok : Covers project (rule n) b x (rowGoal n) w) (e : Exams n r x w) :
    ∃ u, Covered n b x u ∧ ∀ a,count a (u.map Prod.fst)=count a w := by
  obtain ⟨v,run,pay⟩ := e true [] (Nat.zero_le _)
  obtain ⟨u,len,active⟩ := paid_signs run
  refine ⟨u,?_,by rw [len];exact pay⟩
  intro P size clean
  obtain ⟨l,path,cap⟩ := ok P size clean
  obtain ⟨l',back,forward⟩ := oriented path
  refine ⟨l',forward,?_⟩
  intro z
  obtain ⟨a,s⟩ := z
  apply halve a _ _ ((net forward clean a).trans (active P clean a).symm) _ s
  rw [back,collapse,len,forgotten pay (forget P)]
  exact cap a

theorem restore {u : List (Real n)} (ok : Covered n b x u)
    (eq : ∀ a,count a (u.map Prod.fst)=count a w) :
    Covers project (rule n) b x (rowGoal n) w := by
  intro P size clean
  obtain ⟨l,path,bound⟩ := ok P size clean
  have strip {x y : View n P} {r : List (Face n)} (p : Charged (ruleD n P) x r y) :
      Charged (rule n P) x (r.map Prod.fst) y := by
    induction p with
    | root => exact .root
    | snoc _ e ih =>
      rw [List.map_append]
      exact .snoc ih e.1
  refine ⟨_,strip path,?_⟩
  intro a
  rw [←forgotten eq (forget P),←collapse,split_count,split_count]
  exact Nat.add_le_add (bound _) (bound _)

theorem equivalence (e : Exams n r x w) :
    Covers project (rule n) b x (rowGoal n) w ↔
      ∃ u,Covered n b x u ∧ ∀ a,count a (u.map Prod.fst)=count a w :=
  ⟨fun ok => orient ok e,fun ⟨_,ok,eq⟩ => restore ok eq⟩

theorem wallet (ok : Permitted n b r x m) :
    ∃ u,Covered n b x u ∧ u.length=m := by
  obtain ⟨_,w,len,paths,_,exam⟩ := ok
  obtain ⟨u,cover,pay⟩ := orient paths exam
  have unit {T : Type} (z : List T) : cost (fun _ => 1) z=z.length := by
    induction z with
    | nil => rfl
    | cons _ _ ih => rw [cost_cons,ih,List.length_cons,Nat.add_comm]
  have hit := cost_eq pay (fun _ => 1)
  rw [unit,unit,List.length_map] at hit
  exact ⟨u,cover,hit.trans len⟩

#print axioms halve
#print axioms orient
#print axioms restore
#print axioms equivalence
#print axioms wallet
end Geo.Wind
