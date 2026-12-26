/-
SPDX-License-Identifier: MIT
按带、槽选择 q² 个互异数字块。置换保持槽号的总和。
每个可读中点已累计至少 q²(4q+2) 步曼哈顿费用。
-/
import GeoMiddle
open Parking OptimalSearch Belt.Reversed
namespace Geo
set_option maxHeartbeats 1100000
variable {X I : Type} {q n : Nat}

theorem sum_drop [DecidableEq X] (w : X → Nat) (x : X) (l : List X) :
    total ((remove x l).map w) + (if x∈l then w x else 0) ≤ total (l.map w) := by
  induction l with
  | nil => simp [remove,total]
  | cons y l ih =>
    by_cases e : y=x
    · subst y
      simp [remove] at ih
      simp [remove,List.filter,total]
      omega
    simp [remove] at ih
    simp [remove,List.filter,total,e,Ne.symm e]
    omega

theorem sum_subset [DecidableEq X] (w : X → Nat) {a b : List X}
    (clean : Distinct a) (inside : ∀ x, x∈a → x∈b) : total (a.map w)≤total (b.map w) := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    have sub : ∀ y, y∈a → y∈remove x b := by
      intro y hy
      refine List.mem_filter.mpr ⟨inside _ (by simp [hy]),decide_eq_true ?_⟩
      intro eq
      subst y
      exact clean.1 hy
    have rest := ih clean.2 sub
    have extra := sum_drop w x b
    rw [if_pos (inside x (by simp))] at extra
    rw [List.map_cons,total]
    omega

theorem sum_images [DecidableEq X] (f : I → X) (w : X → Nat)
    (inj : ∀ i j, f i=f j → i=j) {a : List I} (clean : Distinct a)
    {b : List X} (full : ∀ x, x∈b) : total (a.map (fun i => w (f i)))≤total (b.map w) := by
  have h := sum_subset w (b:=b) (distinct_image inj clean) (fun x _ => full x)
  rw [List.map_map] at h
  exact h

theorem sum_flat (l : List X) (h : Nat) :
    total (l.map (fun _ => h))=l.length*h := by
  induction l with
  | nil => simp [total]
  | cons _ _ ih =>
    rw [List.map_cons,total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

abbrev LedgerCode (q : Nat) := Fin (q*q)
def ledgerBelt (k : LedgerCode q) := k.val / q
def ledgerSlot (pos : 0<q) (k : LedgerCode q) : Fin q := ⟨k.val%q,Nat.mod_lt _ pos⟩
theorem belt_lt (k : LedgerCode q) : ledgerBelt k<q := Nat.div_lt_of_lt_mul k.isLt

def transported (p : Nat → Perm q) (pos : 0<q) (k : LedgerCode q) : LedgerCode q :=
  ⟨q*ledgerBelt k+((p (ledgerBelt k)).to (ledgerSlot pos k)).val,by
    have e := Nat.mul_le_mul_left q (show ledgerBelt k+1≤q from belt_lt k)
    rw [Nat.mul_succ] at e
    have := ((p (ledgerBelt k)).to (ledgerSlot pos k)).isLt
    omega⟩

theorem transported_belt (p : Nat → Perm q) (pos : 0<q) (k : LedgerCode q) :
    ledgerBelt (transported p pos k)=ledgerBelt k := by
  simp only [ledgerBelt,transported]
  rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (Fin.isLt _),Nat.add_zero]

theorem transported_slot (p : Nat → Perm q) (pos : 0<q) (k : LedgerCode q) :
    ledgerSlot pos (transported p pos k)=(p (ledgerBelt k)).to (ledgerSlot pos k) := by
  apply Fin.ext
  change (q*ledgerBelt k+((p (ledgerBelt k)).to (ledgerSlot pos k)).val)%q=_
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem code_eq (pos : 0<q) {k h : LedgerCode q} (r : ledgerBelt k=ledgerBelt h) (c : ledgerSlot pos k=ledgerSlot pos h) :
    k=h := Fin.ext (Belt.recover (congrArg Fin.val c) r)

theorem transported_inj (p : Nat → Perm q) (pos : 0<q) (i j : LedgerCode q)
    (eq : transported p pos i=transported p pos j) : i=j := by
  have r := congrArg ledgerBelt eq
  rw [transported_belt,transported_belt] at r
  have c := congrArg (ledgerSlot pos) eq
  rw [transported_slot,transported_slot,r] at c
  have m := congrArg (p (ledgerBelt j)).back c
  rw [Perm.left,Perm.left] at m
  exact code_eq pos r m


theorem chosen_tiles (two : 2≤q) (fit : 256*q≤n) (pos : 0<q) :
    ∃ v : LedgerCode q → Number n, (∀ i j, v i=v j → i=j) ∧
      ∀ i, (rowGoal n).1 (v i)=sample q (ledgerBelt i) (ledgerSlot pos i) := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (fun k : LedgerCode q =>
    sample_has_label two fit (belt_lt k) (ledgerSlot pos k))
  refine ⟨v,?_,hv⟩
  intro i j eq
  have h := hv i
  rw [eq,hv] at h
  have r := congrArg Prod.fst h
  have c := congrArg Prod.snd h
  simp only [sample] at r c
  exact code_eq pos (by omega) (Fin.ext (by omega))

theorem readable_score (two : 2≤q) (fit : 256*q≤n) {p : Nat → Perm q} {u : Normal n}
    (read : Readable n q p u) : (q*q)*(4*q+2) ≤ score n u := by
  have pos : 0<q := by omega
  obtain ⟨v,inj,atV⟩ := chosen_tiles two fit pos
  let w := weight (rowGoal n) u
  let z := fun k : LedgerCode q => 4*(ledgerSlot pos k).val
  let travel := transported p pos
  have entry (k : LedgerCode q) : w (v k) + z (travel k) = (4*q+2)+z k := by
    dsimp only [w,z,travel,weight,md]
    rw [read _ (belt_lt k) _ _ (atV k),atV,transported_slot]
    simp only [sample,stored]
    have := ((p (ledgerBelt k)).to (ledgerSlot pos k)).isLt
    omega
  have h : (fun k => w (v k) + z (travel k))=(fun k => (4*q+2)+z k) := funext entry
  let l := Belt.indices (q*q)
  have first : total (l.map (fun k => w (v k))) ≤ score n u :=
    sum_images v w inj (Belt.index_fresh _) (complete_labels n)
  have second : total (l.map (fun k => z (travel k))) ≤ total (l.map z) :=
    sum_images travel z (transported_inj p pos) (Belt.index_fresh _) all_indices
  have sums := congrArg (fun f => total (l.map f)) h
  dsimp only at sums
  rw [total_add (fun k => w (v k)) (fun k => z (travel k)),
    total_add (fun _ => 4*q+2) z,sum_flat,show l.length=q*q from Belt.index_size _] at sums
  omega

#print axioms readable_score
end Geo
