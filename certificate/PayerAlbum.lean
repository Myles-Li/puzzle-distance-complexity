-- SPDX-License-Identifier: MIT
-- 统一中间盘既满足投影计数预算，又在所有逆序读数上留足余量。
import PayerTurn
import PayerWildcard
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
open Payer Nest
variable {n q k h : Nat} {S : Normal n}

def Album (n q k : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧ S.2=(edge q,3) ∧
    ∃ M : Fin (multiplicity q) → Normal n,
      (∀ i j,M i=M j → i=j) ∧ ∀ j,Route n S (M j) ∧ depth q≤score n (M j) ∧
        (M j).2=(1,1) ∧ Readable n q (layers q j) (M j) ∧ Doors n k (M j) ∧ Verified n (M j)

theorem Album.gallery (a : Album n q k S) : Gallery n q k S := by
  obtain ⟨fill,opt,blank,M,inj,good⟩ := a
  refine ⟨fill,opt,blank,M,inj,?_⟩
  intro i
  obtain ⟨route,low,corner,raw,doors,_⟩ := good i
  exact ⟨route,low,corner,raw,doors⟩

end Geo.Axis
namespace Geo.Comb
open Payer Axis Nest
variable {n q k h : Nat} {l : Loom n k h}

theorem album (room : Room n k h (edge q)) (peaks : Teeth l)
    {z m : Nat} (o : BandZero l z) (size : 2*m+1<k) (large : n-1≤m*m) (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n ((h+1)*k) (multiplicity q) (depth q) S ∧
      Album n q ((h+1)*(k-1)) S := by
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
        (∀ i, Slip n u (id i)) ∧ Doors n ((h+1)*(k-1)) u ∧ Verified n u := by
    obtain ⟨f,g,a,b,above,seal,metric,eq,read⟩ := run (layers q j)
    let u := G.board (1,1) f
    have any (i) : Route n S u ∧ Slip n u (id i) := by
      obtain ⟨via,left,right,pa,pb,gone,fee⟩ := G.motion i
      exact LocalGate.connection pos a b above seal metric eq (lab i) pa pb gone fee
    have rt := (any entry).1
    exact ⟨u,rt,G.read entry read _,rfl,fun i => (any i).2,
      doors peaks (by omega) seal metric eq a b above rt,
      o.verify size large seal metric eq a b above rt⟩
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

theorem combined (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n (capacity n q) (multiplicity q) (depth q) S ∧
      Album n q (slots n q) S := by
  let h := (n-(1+8*q))/8-1
  let k := (n-8)/4
  have room : Room n k h (edge q) := by
    dsimp only [k,h,edge]
    constructor <;> omega
  obtain ⟨l,teeth,z,o⟩ := engraved room
  let m := k/3
  have enough : 2*m+1<k := by dsimp only [m,k];omega
  have countM : 42≤m := by dsimp only [m,k];omega
  have big : n-1≤m*m := by
    have mm := Nat.mul_le_mul_right m countM
    have bound : n≤12*m+19 := by dsimp only [m,k];omega
    omega
  have count : (n-(1+8*q))/8=h+1 := by dsimp only [h];omega
  rw [capacity,slots,count]
  exact album room teeth o enough big two fit

#print axioms album
#print axioms combined
end Geo.Comb
