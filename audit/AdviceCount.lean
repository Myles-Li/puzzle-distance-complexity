-- SPDX-License-Identifier: MIT
-- 计算任意短建议串在固定尺寸的一整组合法查询上的否定数。
-- 全表正确时该数必须等于隐藏偏移，故未出现的数就是一个反例。
import SizeSparse
set_option maxHeartbeats 750000
namespace SizeGate.Diagonal
open Threshold Mode
abbrev Reader := Bits → Tape → Bool

def short : Nat → List Bits
  | 0 => []
  | d+1 => []::((short d).map (fun v => false::v) ++ (short d).map (fun v => true::v))
theorem short_len (d : Nat) : (short d).length+1=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [short,List.length_cons,List.length_append,List.length_map,Nat.pow_succ]
    omega
theorem mem_cat {X : Type} {x : X} {l r : List X} : x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => simp
  | cons h t ih => simp [ih,or_assoc]
theorem short_mem (d : Nat) (v : Bits) : v∈short d ↔ v.length<d := by
  induction d generalizing v with
  | zero => simp [short]
  | succ d ih =>
    cases v with
    | nil => simp [short]
    | cons b v =>
      cases b <;> simp [short,mem_cat,ih] <;> omega

def dropN (x : Nat) (xs : List Nat) := xs.filter (fun y => decide (y≠x))
theorem dropN_len (x : Nat) (xs : List Nat) :
    (dropN x xs).length≤xs.length ∧ (x∈xs → (dropN x xs).length<xs.length) := by
  induction xs with
  | nil => simp [dropN]
  | cons y ys ih =>
    by_cases e : x=y
    · subst y
      simp [dropN] at ih ⊢; omega
    have f := Ne.symm e
    have z : dropN x (y::ys)=y::dropN x ys := by simp [dropN,f]
    rw [z,List.length_cons,List.length_cons]
    exact ⟨Nat.succ_le_succ ih.1,fun h => Nat.succ_lt_succ (ih.2 ((List.mem_cons.mp h).resolve_left e))⟩

def absent : Nat → List Nat → Nat
  | 0,_ => 0
  | m+1,L => if m∈L then absent m (dropN m L) else m

theorem absent_ok (m : Nat) (xs : List Nat) (h : xs.length<m) :
    absent m xs<m ∧ absent m xs∉xs := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
    rw [absent]
    split
    · rename_i mem
      obtain ⟨small,miss⟩ := ih (dropN m xs) (by have := (dropN_len m xs).2 mem; omega)
      refine ⟨by omega,?_⟩
      intro prev
      exact miss (List.mem_filter.mpr ⟨prev,decide_eq_true (Nat.ne_of_lt small)⟩)
    rename_i gone
    exact ⟨Nat.lt_succ_self _,gone⟩

-- 查询预算组成一段等位长连续整数，起点为 4·2^d。
def probe (n d b : Nat) := encode unary n (4*2^d+b)
theorem probe_len (n d b : Nat) (hb : b<2^d) : (probe n d b).length=n+d+4 := by
  have e : 4*2^d=2^(d+2) := by rw [Nat.pow_add,Nat.mul_comm]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right d 2)
  rw [probe,unary_len,e,width_at b (d+2) (Nat.lt_of_lt_of_le hb l)]
  omega

def countNo (R : Reader) (n d : Nat) (v : Bits) : Nat → Nat
  | 0 => 0
  | k+1 => if R v (probe n d k) then countNo R n d v k else countNo R n d v k+1

theorem counted (R : Reader) (n d : Nat) (v : Bits) (t m : Nat)
    (h : ∀ b, b<m → (R v (probe n d b)=true ↔ t≤b)) :
    countNo R n d v m=min t m := by
  induction m with
  | zero => simp [countNo]
  | succ m ih =>
    have e := ih (fun b hb => h b (by omega))
    rw [countNo,e]
    have g := h m (Nat.lt_succ_self _)
    split
    · rename_i yes
      have le := g.mp yes
      rw [Nat.min_eq_left le,Nat.min_eq_left (Nat.le_succ_of_le le)]
    rename_i no
    have gt : m<t := Nat.lt_of_not_ge (fun e => no (g.mpr e))
    rw [Nat.min_eq_right (Nat.le_of_lt gt),Nat.min_eq_right gt]

def hiddenOffset (R : Reader) (n d : Nat) :=
  absent (2^d) ((short d).map (fun v => countNo R n d v (2^d)))
theorem offset_range (R : Reader) (n d : Nat) : hiddenOffset R n d<2^d := by
  apply (absent_ok _ _ _).1
  rw [List.length_map]
  have := short_len d; omega

-- 对合法查询完全正确的建议长度至少为 d。包括变长、更短、空建议。
theorem needs (R : Reader) (n d : Nat) (hn : 2≤n)
    (D : Nat → Nat) (value : D n=4*2^d+hiddenOffset R n d)
    (v : Bits) (correct : ∀ w : Tape, w.length=n+d+4 →
      (R v w=true ↔ Gate (threshold D) unary w)) : d≤v.length := by
  have pat : ∀ b, b<2^d →
      (R v (probe n d b)=true ↔ hiddenOffset R n d≤b) := by
    intro b hb
    rw [correct _ (probe_len _ _ _ hb)]
    simp only [probe,Gate,parse_code unary _ _ hn,threshold,value]
    omega
  have c := counted R n d v _ _ pat
  rw [Nat.min_eq_left (Nat.le_of_lt (offset_range R n d))] at c
  have h : ((short d).map (fun w => countNo R n d w (2^d))).length<2^d := by
    rw [List.length_map]; have := short_len d; omega
  apply Nat.le_of_not_gt
  intro small
  exact (absent_ok _ _ h).2 (List.mem_map.mpr ⟨v,(short_mem _ _).mpr small,c⟩)

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.absent_ok
#print axioms SizeGate.Diagonal.needs
