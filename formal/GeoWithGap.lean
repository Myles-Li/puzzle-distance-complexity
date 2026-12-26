-- SPDX-License-Identifier: MIT
import GeoAddition

/-!
所有首段均可独立选择出入口，但置换截面的任意盘本身不随入口改变。
-/
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open Nest
variable {n q k N r : Nat} {G : LocalGate n q k} {S : Normal n}

def Family (n k N r : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
  ∃ (id : Fin k → Number n) (M : Fin N → Normal n),
    (∀ i j, id i=id j → i=j) ∧ (∀ i j, M i=M j → i=j) ∧
    ∀ j, Route n S (M j) ∧ r≤score n (M j) ∧ ∀ i, Slip n (M j) (id i)

def Marked (n q : Nat) (S : Normal n) :=
  S.2=(edge q,3) ∧ ∃ M : Fin (multiplicity q) → Normal n,
    (∀ i j, M i=M j → i=j) ∧ ∀ j, Route n S (M j) ∧ depth q≤score n (M j) ∧
    (M j).2=(1,1) ∧ Readable n q (layers q j) (M j)

theorem LocalGate.marked (G : LocalGate n q k) (two : 2≤q) (fit : 256*q≤n) (many : 0<k) :
    ∃ S, Family n k (multiplicity q) (depth q) S ∧ Marked n q S := by
  have pos : 0<n := by omega
  have room : edge q≤n := by unfold edge; omega
  obtain ⟨t,run⟩ := tape_all (by omega) room (ribbon two fit) q (Nat.le_refl _)
  obtain ⟨id,uniq,lab⟩ := G.port_label pos
  let S := G.board (edge q,3) t
  let entry : Fin k := ⟨0,many⟩
  have one (j : Fin (multiplicity q)) :
      ∃ u, Route n S u ∧ Readable n q (layers q j) u ∧ u.2=(1,1) ∧ ∀ i, Slip n u (id i) := by
    obtain ⟨f,g,a,b,above,seal,metric,eq,read⟩ := run (layers q j)
    let u := G.board (1,1) f
    have any (i) : Route n S u ∧ Slip n u (id i) := by
      obtain ⟨via,left,right,pa,pb,gone,fee⟩ := G.motion i
      exact LocalGate.connection pos a b above seal metric eq (lab i) pa pb gone fee
    exact ⟨u,(any entry).1,G.read entry read _,rfl,fun i => (any i).2⟩
  obtain ⟨M,facts⟩ := Classical.axiomOfChoice one
  have sample := (facts ⟨0,positive q⟩).1
  have inj : ∀ i j, M i=M j → i=j := by
    intro i j e
    have h := (facts i).2.1
    rw [e] at h
    exact distinguish two fit h (facts j).2.1
  have far := fun j => readable_score two fit (facts j).2.1
  exact ⟨S,⟨sample.1,sample.2.2.1,id,M,uniq,inj,fun j =>
    ⟨(facts j).1,far j,(facts j).2.2.2⟩⟩,rfl,M,inj,fun j =>
      ⟨(facts j).1,far j,(facts j).2.2.1,(facts j).2.1⟩⟩

theorem LocalGate.family (G : LocalGate n q k) (two : 2≤q) (fit : 256*q≤n) (many : 0<k) :
    ∃ S, Family n k (multiplicity q) (depth q) S := by
  obtain ⟨S,data,_⟩ := G.marked two fit many
  exact ⟨S,data⟩

theorem Gate.family (G : Gate n q k) (two : 2≤q) (fit : 256*q≤n) (many : 0<k) :
    ∃ S, Family n k (multiplicity q) (depth q) S :=
  G.localize.family two fit many

theorem local_error {u : Normal n} {g h : Nat}
    (first : Walk (RealEdge n) S g u) (last : Walk (RealEdge n) u h (rowGoal n))
    (whole : g+h=score n S+2) :
    score n u≤h ∧ h≤score n u+2 := by
  have step : score n S≤score n u+g := md_walk (clean_labels n) (complete_labels n)
    first (rowGoal n)
  exact ⟨score_le last,by omega⟩
#print axioms LocalGate.family
end Geo
