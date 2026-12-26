/-
SPDX-License-Identifier: MIT
上方预留 8b 行。每个行带仍有 q! 种独立选择，所有停点的未解曼哈顿和
至少 q²(4q+2)，数量为 (q!)^q。
-/
import BasinWall
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
variable {n q b : Nat} {u : Normal n}

theorem shifted_sample (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n)
    {j : Nat} (hj : j<q) (i : Fin q) :
    ∃ v, (rowGoal n).1 v=sample q (b+j) i := by
  have hi := i.isLt
  unfold edge at room
  apply (goal_full (n:=n) (by omega)).2
  · simp only [sample,InBoard]
    omega
  intro eq
  have r := congrArg Prod.fst eq
  simp only [sample,rowGoal] at r
  omega

def select (q b k : Nat) (j : Nat) := layers q k (j-b)

theorem stamp_injective (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n)
    {i j : Fin (multiplicity q)}
    (left : stamp n q b (select q b i) u) (right : stamp n q b (select q b j) u) : i=j := by
  apply Fin.ext
  apply layers_inj (q:=q) (p:=q) i.isLt j.isLt
  intro k hk t
  obtain ⟨v,hv⟩ := shifted_sample two fit room hk t
  have e := (left (b+k) (by omega) (by omega) t v hv).symm.trans
    (right (b+k) (by omega) (by omega) t v hv)
  have col := congrArg Prod.snd e
  simp only [stored,select,show b+k-b=k by omega] at col
  exact Fin.ext (by omega)

theorem shifted_tiles (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n) (pos : 0<q) :
    ∃ v : LedgerCode q → Number n, (∀ i j, v i=v j → i=j) ∧
      ∀ i, (rowGoal n).1 (v i)=sample q (b+ledgerBelt i) (ledgerSlot pos i) := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (fun k : LedgerCode q =>
    shifted_sample two fit room (belt_lt k) (ledgerSlot pos k))
  refine ⟨v,?_,hv⟩
  intro i j eq
  have h := hv i
  rw [eq,hv] at h
  have r := congrArg Prod.fst h
  have c := congrArg Prod.snd h
  simp only [sample] at r c
  exact code_eq pos (by omega) (Fin.ext (by omega))


theorem stamp_score (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n)
    {p : Nat → Perm q} (read : stamp n q b p u) : depth q≤score n u := by
  have pos : 0<q := by omega
  obtain ⟨v,inj,atV⟩ := shifted_tiles two fit room pos
  let w := weight (rowGoal n) u
  let z := fun k : LedgerCode q => 4*(ledgerSlot pos k).val
  let travel := transported (fun j => p (b+j)) pos
  have entry (k : LedgerCode q) : w (v k) + z (travel k) = (4*q+2)+z k := by
    have h := belt_lt k
    dsimp only [w,z,travel,weight,md]
    rw [read (b+ledgerBelt k) (by omega) (by omega) _ _ (atV k),atV,transported_slot]
    simp only [sample,stored]
    have := ((p (b+ledgerBelt k)).to (ledgerSlot pos k)).isLt
    omega
  have h : (fun k => w (v k) + z (travel k))=(fun k => (4*q+2)+z k) := funext entry
  let l := Belt.indices (q*q)
  have first : total (l.map (fun k => w (v k))) ≤ score n u :=
    sum_images v w inj (Belt.index_fresh _) (complete_labels n)
  have second : total (l.map (fun k => z (travel k))) ≤ total (l.map z) :=
    sum_images travel z (transported_inj _ pos) (Belt.index_fresh _) all_indices
  have sums := congrArg (fun f => total (l.map f)) h
  dsimp only at sums
  rw [total_add (fun k => w (v k)) (fun k => z (travel k)),
    total_add (fun _ => 4*q+2) z,sum_flat,show l.length=q*q from Belt.index_size _] at sums
  unfold depth
  omega

theorem protected_origin (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n) :
    ∃ S : Normal n, Arrive n (rowGoal n) S ∧ S.2=(edge (b+q),3) ∧
      (∃ t : Flow, Protected (edge b) t ∧ S=evalBoard n (8*b) t (edge (b+q),3)) ∧
      ∃ Y : Fin (multiplicity q) → Normal n,
      (∀ i j, Y i=Y j → i=j) ∧
      ∀ i, Filled n (Y i) ∧ topClear n (8*b) (Y i) ∧
        depth q≤score n (Y i) ∧ ∃ k, Falls n S k (Y i) := by
  obtain ⟨t,metric,safe,all⟩ := journey two fit room
  let S := evalBoard n (8*b) t (edge (b+q),3)
  have single (k : Fin (multiplicity q)) :
      ∃ y, Arrive n (rowGoal n) S ∧ Filled n y ∧ topClear n (8*b) y ∧
      stamp n q b (select q b k) y ∧ ∃ j, Falls n S j y := by
    obtain ⟨_,_,up,down,left,eq,read⟩ := all (select q b k)
    have fit' : 8*b+1≤n := by unfold edge at room; omega
    have same : ((8*b:Nat):Int)+1=edge b := by unfold edge; omega
    obtain ⟨ok,y,res⟩ := run (by omega) fit' (by omega) same metric safe up down left eq read
    exact ⟨y,ok,res⟩
  obtain ⟨Y,real⟩ := Classical.axiomOfChoice single
  refine ⟨S,(real ⟨0,positive q⟩).1,rfl,⟨t,safe,rfl⟩,Y,?_,?_⟩
  · intro i j eq
    have read := (real i).2.2.2.1
    rw [eq] at read
    exact stamp_injective two fit room read (real j).2.2.2.1
  intro i
  obtain ⟨_,ok,top,read,descent⟩ := real i
  exact ⟨ok,top,stamp_score two fit room read,descent⟩

theorem common_origin (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n) :
    ∃ S : Normal n, Arrive n (rowGoal n) S ∧ S.2=(edge (b+q),3) ∧
      ∃ Y : Fin (multiplicity q) → Normal n,
      (∀ i j, Y i=Y j → i=j) ∧
      ∀ i, Filled n (Y i) ∧ topClear n (8*b) (Y i) ∧
        depth q≤score n (Y i) ∧ ∃ k, Falls n S k (Y i) := by
  obtain ⟨S,ok,blank,_,other⟩ := protected_origin two fit room
  exact ⟨S,ok,blank,other⟩

#print axioms common_origin
#print axioms protected_origin
end Geo.Basin
