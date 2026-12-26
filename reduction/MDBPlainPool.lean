-- SPDX-License-Identifier: MIT
import MDBPlainList
/-! 按子句依次输出五个子程序端口。标签给出该端口的唯一宿主。 -/
namespace MDBudget.Plain
open MDFlow MDScene DirectedTRVB Port
open MDBudget.Input (mapB map_ok doubleB double_ok optionalB optional_ok unionB union_ok
  collect collect_val collect_time linksB links_ok flatten flat_size flat_edge)
open MDBudget.FromTriple (Formula encode catP catP_ok)
open MDFlow.Bip.Source (n m)
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {I J : Type} (F : MDFlow.Triple I J)


def owner (p : Pin I J) : Entry I J := (F.schema.home (some p),p)

theorem concat {A B : Type} (f : A → List B) (l r : List A) :
    gather f (l++r)=gather f l ++ gather f r := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,gather,gather,ih,List.append_assoc]

theorem positive_ok (l : List J) :
    (collect positive (l.map (FromTriple.row F))).val=
    (gather F.schema.extra (l.map Sum.inl)).map (owner F) := by
  rw [collect_val]
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons,gather,List.map_append,ih]
    rfl

theorem internal_ok (l : List (I × Bool)) :
    (collect (internal (J:=J)) l).val=
    (gather F.schema.extra (l.map Sum.inr)).map (owner F) := by
  rw [collect_val]
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := i
    simp only [List.map_cons,gather,List.map_append,ih]
    cases b <;> rfl

theorem pool_ok :
    (pool (encode F)).val=F.schema.pool.map (owner F) ∧
    (pool (encode F)).time≤150*(n F+m F+1) ∧
    (pool (encode F)).val.length=5*(m F+2*n F) := by
  have h := signed_ok F
  have v : (pool (encode F)).val=F.schema.pool.map (owner F) := by
    rw [pool,(catP_ok _ _).1]
    dsimp only [Bill.bind]
    rw [h.1,internal_ok F]
    change (collect positive (F.clauses.seq.map (FromTriple.row F))).val++_=
      (gather F.schema.extra (F.clauses.seq.map Sum.inl++(double F.atoms).seq.map Sum.inr)).map _
    rw [positive_ok F,concat,List.map_append]
  refine ⟨v,?_,?_⟩
  · have a := collect_time positive (encode F).clauses 10 (fun _ _ => Nat.le_refl _)
    have b := collect_time (internal (J:=J)) (double F.atoms).seq 10 (fun _ _ => Nat.le_refl _)
    have c : (collect positive (encode F).clauses).val.length=5*m F := by
      rw [collect_val,←FromTriple.rowLen]
      exact len_gather _ (fun _ => rfl)
    rw [FromTriple.rowLen] at a
    rw [double_size,←show n F=F.atoms.seq.length from rfl] at b
    rw [pool,(catP_ok _ _).2]
    dsimp only [Bill.bind]
    rw [h.1]
    omega
  · rw [v,List.length_map,←(counts F).2.1]
    exact len_gather _ (fun _ => rfl)

variable [DecidableEq I] [DecidableEq J]

theorem select_ok (t : T I J) (l : List (Pin I J)) :
    (select t (l.map (owner F))).val=
    l.filter (fun p => decide (F.schema.home (some p)=some t)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.filter_cons]
    change (select t ((F.schema.home (some p),p)::l.map (owner F))).val=_
    simp [select,ih]

theorem select_time (t : T I J) (l : List (Entry I J)) :
    (select t l).time=2*l.length+1 ∧ (select t l).val.length≤l.length := by
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e l ih =>
    obtain ⟨i,p⟩ := e
    rw [select,List.length_cons]
    dsimp only
    split <;> (try rw [List.length_cons]) <;> exact ⟨by omega,by omega⟩

#print axioms pool_ok
#print axioms select_ok
end MDBudget.Plain
