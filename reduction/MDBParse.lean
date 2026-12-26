-- SPDX-License-Identifier: MIT
import MDBRow
/-!
直接接收 n 和按行输入的数字数组。核验正反向表的一致性，拒绝重号、缺号、
越界号、长度不对和零阶盘。先核对大小，再分配 n² 个位置槽。
-/
namespace MDBudget.Raster
open MDVisit MDJoin ClearRows Belt.Reversed
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
variable {n : Nat} {a : Array Nat} {b : Loc} {X : Normal n}

structure Aligned (n : Nat) (a : Array Nat) (b : Loc) : Prop where
  lookup : ∀ k,k<n*n → InBoard n (get b k) ∧ a.getD (offset n (get b k)) 0=k
  read : ∀ p,InBoard n p →
    a.getD (offset n p) 0<n*n ∧ get b (a.getD (offset n p) 0)=p

def inspect (n : Nat) (a : Array Nat) (b : Loc) (j : Fin (n*n)) :=
  let z := get b j.val
  let k := a.getD j.val 0
  decide (1≤z.1 ∧ z.1≤n ∧ 1≤z.2 ∧ z.2≤n ∧ a.getD (offset n z) 0=j.val ∧
    k<n*n ∧ get b k=pos n j.val)

theorem inspect_ok (j : Fin (n*n)) :
    inspect n a b j=true ↔
      (InBoard n (get b j.val) ∧ a.getD (offset n (get b j.val)) 0=j.val) ∧
      a.getD j.val 0<n*n ∧ get b (a.getD j.val 0)=pos n j.val := by
  simp [inspect,InBoard,and_assoc]

theorem passing :
    (Belt.indices (n*n)).all (inspect n a b)=true ↔ Aligned n a b := by
  rw [List.all_eq_true]
  constructor
  · intro h
    have ok (j : Fin (n*n)) := (inspect_ok j).mp (h j (all_indices _))
    refine ⟨fun k r => (ok ⟨k,r⟩).1,?_⟩
    intro p fit
    have r := (ok ⟨_,(offset_ok fit).1⟩).2
    dsimp only at r
    rwa [pos_offset fit] at r
  intro z j _
  have r := pos_ok (n:=n) j.isLt
  have t := z.read _ r.1
  rw [r.2] at t
  exact (inspect_ok j).mpr ⟨z.lookup _ j.isLt,t⟩

theorem aligned_good (z : Aligned n a b) (dim : a.size=n*n) (hn : 0<n) :
    Belt.Solid n (index n b) ∧ Packed n (index n b) a := by
  have origin := z.lookup 0 (Nat.mul_pos hn hn)
  have tile (i : Number n) := z.lookup (i.val+1) (by omega)
  have u : Packed n (index n b) a :=
    ⟨dim,origin.2,fun i => (tile i).2⟩
  refine ⟨⟨⟨origin.1,fun i => (tile i).1,?_,?_⟩,?_⟩,u⟩
  · intro i e
    have h := u.tile i
    rw [e,u.blank] at h
    omega
  · intro i j e
    have h := u.tile i
    rw [e,u.tile] at h
    exact Fin.ext (Nat.succ.inj h.symm)
  intro p fit ne
  obtain ⟨s,e⟩ := z.read p fit
  cases t : a.getD (offset n p) 0 with
  | zero =>
    rw [t] at e
    exact False.elim (ne e.symm)
  | succ k =>
    rw [t] at e s
    exact ⟨⟨k,by omega⟩,e⟩

theorem good_aligned (full : Belt.Solid n X) (state : Packed n X a)
    (whereAt : index n b=X) : Aligned n a b := by
  subst X
  constructor
  · intro k d
    cases k with
    | zero => exact ⟨full.1.blank,state.blank⟩
    | succ i =>
      let j : Number n := ⟨i,by omega⟩
      exact ⟨full.1.labeled j,state.tile j⟩
  intro p h
  refine ⟨(tile_value full state h).2,?_⟩
  by_cases blank : p=(index n b).2
  · rw [blank,state.blank];rfl
  obtain ⟨i,e⟩ := full.2 p h blank
  rw [←e,state.tile];rfl

def parse (n : Nat) (a : Array Nat) : Bill (Option (Normal n)) :=
  if 0<n ∧ a.size=n*n then
    let j := indices n
    let u := refresh n a j.val
    ⟨if j.val.all (inspect n a u.val) then some (index n u.val) else none,
      j.time+u.time+6*j.val.length+4⟩
  else ⟨none,1⟩

theorem parse_time (n : Nat) (a : Array Nat) :
    (parse n a).time≤10*a.size+7 := by
  rw [parse]
  split
  · rename_i d
    simp only [refresh,(ids n).1,(ids n).2,(invert_ok _ _ _ _).2,Belt.index_size]
    omega
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem parse_ok :
    (parse n a).val=some X ↔ Belt.Solid n X ∧ Packed n X a := by
  rw [parse]
  split
  · rename_i h
    dsimp only
    rw [(ids n).1]
    split
    · rename_i t
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ aligned_good (passing.mp t) h.2 h.1,
        fun ⟨f,p⟩ => refresh_ok f p⟩
    rename_i bad
    exact iff_of_false (by intro e;cases e) (fun ⟨f,p⟩ =>
      bad (passing.mpr (good_aligned f p (refresh_ok f p))))
  rename_i bad
  apply iff_of_false (by intro e;cases e)
  rintro ⟨f,p⟩
  have h := f.1.blank
  unfold InBoard at h
  exact bad ⟨by omega,p.extent⟩

#print axioms parse_time
#print axioms parse_ok
end MDBudget.Raster
