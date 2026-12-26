-- SPDX-License-Identifier: MIT
-- 将共同中间盘的置换读数和可省去的窗口放到同一组实际盘上。
import PayerAccess
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
open Payer Nest
variable {n q k h : Nat} {S : Normal n}

def Gallery (n q k : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧ S.2=(edge q,3) ∧
    ∃ M : Fin (multiplicity q) → Normal n,
      (∀ i j,M i=M j → i=j) ∧ ∀ j,Route n S (M j) ∧ depth q≤score n (M j) ∧
        (M j).2=(1,1) ∧ Readable n q (layers q j) (M j) ∧ Doors n k (M j)

theorem Gallery.marked (m : Gallery n q k S) : Marked n q S := by
  obtain ⟨_,_,blank,M,inj,good⟩ := m
  refine ⟨blank,M,inj,?_⟩
  intro j
  obtain ⟨route,low,corner,raw,_⟩ := good j
  exact ⟨route,low,corner,raw⟩

end Geo.Axis
namespace Geo.Comb
open Payer Axis Nest
variable {n q k h : Nat} {l : Loom n k h}

theorem array (room : Room n k h (edge q)) (peaks : Teeth l)
    (enough : 2≤k) (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n ((h+1)*k) (multiplicity q) (depth q) S ∧
      Gallery n q ((h+1)*(k-1)) S := by
  obtain ⟨r⟩ := road_available room
  let G := gate room r l
  have pos : 0<n := by omega
  have space : edge q≤n := by unfold edge;omega
  obtain ⟨t,run⟩ := tape_all (by omega) space (ribbon two fit) q (Nat.le_refl _)
  obtain ⟨id,uniq,lab⟩ := G.port_label pos
  let S := G.board (edge q,3) t
  let entry : Fin ((h+1)*k) := ⟨0,Nat.mul_pos (by omega) (by omega)⟩
  have one (j : Fin (multiplicity q)) :
      ∃ u, Route n S u ∧ Readable n q (layers q j) u ∧ u.2=(1,1) ∧
        (∀ i, Slip n u (id i)) ∧ Doors n ((h+1)*(k-1)) u := by
    obtain ⟨f,g,a,b,above,seal,metric,eq,read⟩ := run (layers q j)
    let u := G.board (1,1) f
    have any (i) : Route n S u ∧ Slip n u (id i) := by
      obtain ⟨via,left,right,pa,pb,gone,fee⟩ := G.motion i
      exact LocalGate.connection pos a b above seal metric eq (lab i) pa pb gone fee
    have rt := (any entry).1
    exact ⟨u,rt,G.read entry read _,rfl,fun i => (any i).2,
      doors peaks enough seal metric eq a b above rt⟩
  obtain ⟨M,facts⟩ := Classical.axiomOfChoice one
  have sample := (facts ⟨0,positive q⟩).1
  have inj : ∀ i j, M i=M j → i=j := by
    intro i j e
    have h := (facts i).2.1
    rw [e] at h
    exact distinguish two fit h (facts j).2.1
  have far := fun j => readable_score two fit (facts j).2.1
  exact ⟨S,⟨sample.1,sample.2.2.1,id,M,uniq,inj,fun j =>
    ⟨(facts j).1,far j,(facts j).2.2.2.1⟩⟩,
    sample.1,sample.2.2.1,rfl,M,inj,fun j =>
      ⟨(facts j).1,far j,(facts j).2.2.1,(facts j).2.1,(facts j).2.2.2.2⟩⟩

def slots (n q : Nat) := ((n-(1+8*q))/8)*((n-8)/4-1)

theorem supply (two : 2≤q) (fit : 256*q≤n) :
    n*n≤35*slots n q ∧ slots n q≤capacity n q := by
  unfold slots capacity
  have a : 5*n≤42*((n-(1+8*q))/8) := by omega
  have b : 6*n≤25*((n-8)/4-1) := by omega
  have le := Nat.mul_le_mul a b
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 42] at le
  exact ⟨by omega,Nat.mul_le_mul_left _ (by omega)⟩

theorem landscape (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n (capacity n q) (multiplicity q) (depth q) S ∧
      Gallery n q (slots n q) S := by
  let h := (n-(1+8*q))/8-1
  let k := (n-8)/4
  have room : Room n k h (edge q) := by
    dsimp only [k,h,edge]
    constructor <;> omega
  obtain ⟨l,teeth⟩ := available_teeth room
  have count : (n-(1+8*q))/8=h+1 := by dsimp only [h];omega
  rw [capacity,slots,count]
  exact array room teeth (by omega) two fit

#print axioms array
#print axioms supply
#print axioms landscape

-- MARKER
end Geo.Comb
