-- SPDX-License-Identifier: MIT
-- 一条项记录一个块位置、系数和可选的输入线。非恒定项的系数仍可大于一，
-- 因为写入的是一个常数或零，故其每一位都只连接常量或同一输入位。
import QWeightImports
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine
structure Pin where
  place : Nat
  scale : Nat
  src : Option Nat
  deriving DecidableEq

def fixed (j a : Nat) : Pin := ⟨j,a,none⟩
def wire (j a i : Nat) : Pin := ⟨j,a,some i⟩

def Pin.val (x : Bits) (p : Pin) :=
  match p.src with
  | none => p.scale
  | some i => p.scale*x i

def scan (f : Pin → Nat) : List Pin → Nat
  | [] => 0
  | p::ps => f p+scan f ps

def mass := scan Pin.scale
def packVal (B : Nat) (x : Bits) := scan (fun p => Pin.val x p * B^p.place)
def atSlot (j : Nat) (x : Bits) := scan (fun p => if p.place=j then Pin.val x p else 0)

def driven (m : Nat) (p : Pin) := ∀ i, p.src=some i → i<m
def fit (m : Nat) (ps : List Pin) := ∀ p, p∈ps → driven m p
def privatePins (ps : List Pin) := ∀ p, p∈ps → ∀ i, p.src=some i →
    ∀ q, q∈ps → q.place=p.place → q.src=some i

def rack (f : Nat → List Pin) : Nat → List Pin
  | 0 => []
  | m+1 => rack f m++f m

variable {m r i B j N : Nat} {x : Bits} {p : Pin} {ps : List Pin}

theorem scan_append (f : Pin → Nat) (u v : List Pin) : scan f (u++v)=scan f u+scan f v := by
  induction u with
  | nil => simp [scan]
  | cons p u ih => simp [scan,ih,Nat.add_assoc]

theorem scan_rack (f : Pin → Nat) (l : Nat → List Pin) (m : Nat) :
    scan f (rack l m)=total m (fun i => scan f (l i)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rack,scan_append,ih,total]

theorem mem_pair {l t : List Pin} : p∈l++t ↔ p∈l ∨ p∈t := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,or_assoc]

theorem mem_rack {f : Nat → List Pin} (mem : p∈rack f m) : ∃ i, i<m ∧ p∈f i := by
  induction m with
  | zero => simp [rack] at mem
  | succ m ih =>
    rw [rack,mem_pair] at mem
    rcases mem with prev|last
    · obtain ⟨i,hi,m⟩ := ih prev
      exact ⟨i,by omega,m⟩
    exact ⟨m,Nat.lt_succ_self _,last⟩

theorem val_bound (hx : Binary m x) (ok : driven m p) : Pin.val x p≤p.scale := by
  unfold Pin.val
  cases e : p.src with
  | none => exact Nat.le_refl _
  | some i =>
    have low := Nat.mul_le_mul_left p.scale (hx i (ok i e))
    rwa [Nat.mul_one] at low

theorem slot_bound (hx : Binary m x) (ok : fit m ps) (j : Nat) : atSlot j x ps≤mass ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have u := val_bound hx (ok p (List.mem_cons_self _ _))
    have v := ih (fun t h => ok t (List.mem_cons_of_mem _ h))
    simp only [atSlot,mass,scan] at v ⊢
    split <;> omega

theorem pack_bound (hx : Binary m x) (ok : fit m ps)
    (basePos : 0<B) (room : mass ps<B)
    (top : ∀ p, p∈ps → p.place<N) : packVal B x ps<B^N := by
  cases N with
  | zero =>
    cases ps with
    | nil => exact Nat.zero_lt_one
    | cons p ps => exact False.elim (Nat.not_lt_zero _ (top p (List.mem_cons_self _ _)))
  | succ N =>
    suffices le : packVal B x ps≤mass ps*B^N by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos basePos))
    clear room
    induction ps with
    | nil => simp [packVal,mass,scan]
    | cons p ps ih =>
      have prev := ih (fun t h => ok t (List.mem_cons_of_mem _ h))
        (fun t h => top t (List.mem_cons_of_mem _ h))
      have val := val_bound hx (ok p (List.mem_cons_self _ _))
      have exp := Nat.le_of_lt_succ (top p (List.mem_cons_self _ _))
      simp only [packVal,mass,scan,Nat.add_mul] at prev ⊢
      exact Nat.add_le_add (Nat.mul_le_mul val (Nat.pow_le_pow_right basePos exp)) prev

end WeightProjection
