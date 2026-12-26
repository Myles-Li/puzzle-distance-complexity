-- SPDX-License-Identifier: MIT
import LoopThreeSupport

/-!
不依赖额外数学库的有限计数。按真实盘的每个格子计一次，
而非假定枚举无重复。输入位表可用任意整型编号的互异性认证。
-/
namespace LoopLock.ThreeWay
open Choice
variable {α β : Type}

def Clean : List α → Prop
  | [] => True
  | a::as => a∉as ∧ Clean as

theorem clean_ids {ids : List α} {f : α → Int} (h : distinct (ids.map f)) :
    Clean ids := by
  induction ids with
  | nil => exact True.intro
  | cons a ids ih =>
    rw [List.map_cons,distinct] at h
    exact ⟨fun e => h.1 (List.mem_map.mpr ⟨a,e,rfl⟩),ih h.2⟩

theorem clean_cat {x y : List Cell} (a : Clean x) (b : Clean y)
    (sep : ∀ p, p∈x → p∉y) : Clean (x++y) := by
  induction x with
  | nil => exact b
  | cons p x ih =>
    refine ⟨?_,ih a.2 (fun q m => sep q (List.mem_cons.mpr (.inr m)))⟩
    exact fun e => (Choice.mem_cat _ _ _).mp e |>.elim a.1 (sep p (List.mem_cons_self _ _))

theorem clean_stripe (r : Int) (m : Nat) : Clean (stripe r m) := by
  induction m with
  | zero => exact True.intro
  | succ m ih =>
    refine ⟨?_,ih⟩
    intro e
    exact (Int.lt_irrefl _) ((mem_stripe _ _ _).mp e).2.2

theorem clean_cells (w m : Nat) : Clean (cells w m) := by
  induction m with
  | zero => exact True.intro
  | succ m ih =>
    refine clean_cat (clean_stripe m w) ih ?_
    intro p a b
    have eq := ((mem_stripe _ _ _).mp a).1
    have lt := ((mem_cells _ _ _).mp b).1.2
    omega

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + total f as

theorem total_eq {l : List α} {f g : α → Nat} (e : ∀ a, a∈l → f a=g a) :
    total f l=total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,total,e a (List.mem_cons_self _ _),ih (fun i m => e i (List.mem_cons.mpr (.inr m)))]

theorem total_zero (l : List α) : total (fun _ => 0) l=0 := by
  induction l <;> simp_all [total]

theorem total_one (l : List α) : total (fun _ => 1) l=l.length := by
  induction l <;> simp_all [total,Nat.add_comm]

theorem total_add (l : List α) (f g : α → Nat) :
    total (fun a => f a + g a) l=total f l+total g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total,ih]; omega

theorem total_swap (x : List α) (y : List β) (f : α → β → Nat) :
    total (fun a => total (f a) y) x=total (fun b => total (fun a => f a b) x) y := by
  induction x with
  | nil => exact (total_zero y).symm
  | cons a x ih =>
    simp only [total,ih]
    exact (total_add y _ _).symm

def hit [DecidableEq α] (a b : α) := if a=b then 1 else 0

theorem hits [DecidableEq α] {l : List α} (c : Clean l) (a : α) :
    total (hit a) l=if a∈l then 1 else 0 := by
  induction l with
  | nil => simp [total]
  | cons b l ih =>
    rw [total,ih c.2,hit]
    by_cases e : a=b
    · subst b
      simp [c.1]
    simp [e]

theorem hit_comm [DecidableEq α] (a b : α) : hit a b=hit b a := by
  simp [hit,eq_comm]

theorem same_length [DecidableEq α] {l r : List α} (x : Clean l) (y : Clean r)
    (e : ∀ a, a∈l ↔ a∈r) : l.length=r.length := by
  have left : total (fun a => total (hit a) r) l=total (fun _ => 1) l := by
    apply total_eq
    intro a m
    rw [hits y,if_pos ((e _).mp m)]
  have right : total (fun b => total (fun a => hit a b) l) r=total (fun _ => 1) r := by
    apply total_eq
    intro b m
    rw [show (fun a => hit a b)=hit b by funext a; exact hit_comm _ _,hits x,if_pos ((e _).mpr m)]
  rw [←total_one l,←total_one r,←left,←right]
  exact total_swap l r hit

theorem clean_filter {x : List α} (c : Clean x) (f : α → Bool) : Clean (x.filter f) := by
  induction x with
  | nil => exact True.intro
  | cons a x ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun e => c.1 (List.mem_filter.mp e).1,ih c.2⟩
    exact ih c.2

#print axioms clean_ids
#print axioms clean_cells
#print axioms same_length

end LoopLock.ThreeWay
