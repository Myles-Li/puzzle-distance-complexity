-- SPDX-License-Identifier: MIT
-- 将每个可见数字组的同行、同列交换试验与原投影预算放在同一批中间盘。
import PayerLineBudget
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
open Payer Nest
variable {n q k h : Nat} {S : Normal n}

def Panels (n q k r : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧ S.2=(edge q,3) ∧
    ∃ M : Fin (multiplicity q) → Normal n,
      (∀ i j,M i=M j → i=j) ∧ ∀ j,Route n S (M j) ∧ depth q≤score n (M j) ∧
        (M j).2=(1,1) ∧ Readable n q (layers q j) (M j) ∧ Doors n k (M j) ∧ Verified n (M j) ∧
        (∀ d,r≥d+1 → Exams n d (M j) (wallet n (M j) (rowGoal n)))

theorem Panels.album {r : Nat} (h : Panels n q k r S) : Album n q k S := by
  obtain ⟨fill,opt,blank,M,inj,good⟩ := h
  refine ⟨fill,opt,blank,M,inj,?_⟩
  intro i
  obtain ⟨route,low,corner,raw,doors,v,_⟩ := good i
  exact ⟨route,low,corner,raw,doors,v⟩

end Geo.Axis
namespace Geo.Comb
open Payer Axis Nest
variable {n q k h : Nat} {l : Loom n k h}

-- 保留制造起盘的同一份几何见证，以便验证几何定价恢复了常数差。
def Built (n q k h : Nat) (S : Normal n) :=
  ∃ (room : Room n k h (edge q)) (r : Road n k h (edge q)) (l : Loom n k h) (f : Flow),
    Sealed (edge q) f ∧ S=(gate room r l).board (edge q,3) f

theorem build (room : Room n k h (edge q)) (peaks : Teeth l)
    {z m : Nat} (o : BandZero l z) (size : 2*m+1<k) (large : n-1≤m*m) (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n ((h+1)*k) (multiplicity q) (depth q) S ∧
      Panels n q ((h+1)*(k-1)) ((h+1)*k) S ∧ Built n q k h S := by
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
        (∀ i, Slip n u (id i)) ∧ Doors n ((h+1)*(k-1)) u ∧ Verified n u ∧
        (∀ d,(h+1)*k≥d+1 → Exams n d u (Axis.wallet n u (rowGoal n))) := by
    obtain ⟨f,g,a,b,above,seal,metric,eq,read⟩ := run (layers q j)
    let u := G.board (1,1) f
    have any (i) : Route n S u ∧ Slip n u (id i) := by
      obtain ⟨via,left,right,pa,pb,gone,fee⟩ := G.motion i
      exact LocalGate.connection pos a b above seal metric eq (lab i) pa pb gone fee
    have rt := (any entry).1
    refine ⟨u,rt,G.read entry read _,rfl,fun i => (any i).2,
      doors peaks (by omega) seal metric eq a b above rt,
      o.verify size large seal metric eq a b above rt,?_⟩
    intro d less axis P size
    obtain ⟨i,miss⟩ := omitted uniq (Nat.lt_of_le_of_lt size less)
    have hj : i.val/k≤h :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul room.enough).mpr i.isLt)
    have hi : i.val%k<k := Nat.mod_lt _ room.enough
    have bypass := gate_bypass room r l hj hi axis (lab i) seal metric eq a b above rt
    exact bypass.replay P miss
  obtain ⟨M,facts⟩ := Classical.axiomOfChoice one
  have sample := (facts ⟨0,positive q⟩).1
  have inj : ∀ i j, M i=M j → i=j := by
    intro i j e
    have h := (facts i).2.1
    rw [e] at h
    exact distinguish two fit h (facts j).2.1
  have far := fun j => readable_score two fit (facts j).2.1
  obtain ⟨_,_,_,_,_,seal,_⟩ := run (layers q 0)
  exact ⟨S,⟨sample.1,sample.2.2.1,id,M,uniq,inj,fun j =>
    ⟨(facts j).1,far j,(facts j).2.2.2.1⟩⟩,
    ⟨sample.1,sample.2.2.1,rfl,M,inj,fun j =>
      ⟨(facts j).1,far j,(facts j).2.2.1,(facts j).2.1,(facts j).2.2.2.2⟩⟩,room,r,l,t,seal,rfl⟩

theorem panels (room : Room n k h (edge q)) (peaks : Teeth l)
    {z m : Nat} (o : BandZero l z) (size : 2*m+1<k) (large : n-1≤m*m) (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n ((h+1)*k) (multiplicity q) (depth q) S ∧
      Panels n q ((h+1)*(k-1)) ((h+1)*k) S := by
  obtain ⟨S,data,active,_⟩ := build room peaks o size large two fit
  exact ⟨S,data,active⟩

theorem build_large (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n (capacity n q) (multiplicity q) (depth q) S ∧
      Panels n q (slots n q) (capacity n q) S ∧
      Built n q ((n-8)/4) ((n-(1+8*q))/8-1) S := by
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
  obtain ⟨S,data,active,print⟩ := build room teeth o enough big two fit
  exact ⟨S,by rw [capacity,count];exact data,by rw [capacity,slots,count];exact active,print⟩

theorem collected (two : 2≤q) (fit : 256*q≤n) :
    ∃ S, Family n (capacity n q) (multiplicity q) (depth q) S ∧
      Panels n q (slots n q) (capacity n q) S := by
  obtain ⟨S,data,active,_⟩ := build_large two fit
  exact ⟨S,data,active⟩

#print axioms build
#print axioms build_large

#print axioms panels
#print axioms collected
end Geo.Comb
