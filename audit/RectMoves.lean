-- SPDX-License-Identifier: MIT
-- 双向的一格循环推，精确词长、逆词、转置和有限步上界。
import RectLayer
import Sweep
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Rect
open P
variable {m n k l : Nat}

def rot (h : 2 ≤ n) : P (Fin n) :=
  ⟨fun i => ⟨TorusSweep.next n i.val,
      TorusSweep.push_in (s:=.down) h i.isLt⟩,
   fun i => ⟨TorusSweep.previous n i.val,
      TorusSweep.pre_in (s:=.down) h i.isLt⟩,
   fun i => Fin.ext (TorusSweep.push_pre (s:=.down) h i.isLt),
   fun i => Fin.ext (TorusSweep.pre_push (s:=.down) h i.isLt)⟩

def R (i : Fin m) (p : P (Fin n)) := rows (fun r => if r=i then p else 1)
def C (j : Fin n) (p : P (Fin m)) := cols (fun c => if c=j then p else 1)
theorem R_app (i : Fin m) (p : P (Fin n)) (x : Grid m n) :
    R i p x=(x.1,if x.1=i then p x.2 else x.2) := by
  by_cases e : x.1=i <;> simp [R,e]
theorem C_app (j : Fin n) (p : P (Fin m)) (x : Grid m n) :
    C j p x=(if x.2=j then p x.1 else x.1,x.2) := by
  by_cases e : x.2=j <;> simp [C,e]
@[simp] theorem R_here (i : Fin m) (p : P (Fin n)) (j : Fin n) :
    R i p (i,j)=(i,p j) := by simp [R_app]
@[simp] theorem C_here (j : Fin n) (p : P (Fin m)) (i : Fin m) :
    C j p (i,j)=(p i,j) := by simp [C_app]
theorem R_skip {i r : Fin m} (p : P (Fin n)) (j : Fin n) (e : r≠i) :
    R i p (r,j)=(r,j) := by simp [R_app,e]
theorem C_skip {j c : Fin n} (p : P (Fin m)) (i : Fin m) (e : c≠j) :
    C j p (i,c)=(i,c) := by simp [C_app,e]
theorem R_mul (i : Fin m) (p q : P (Fin n)) : R i (p*q) = R i p*R i q := by
  apply P.ext; intro x; by_cases e : x.1=i <;> simp [R_app,e]
@[simp] theorem R_one (i : Fin m) : R i (1:P (Fin n))=1 := by
  apply P.ext; intro x; simp [R_app]
@[simp] theorem R_rev (i : Fin m) (p : P (Fin n)) : (R i p).rev=R i p.rev := by
  apply P.mul_cancel_left (R i p)
  rw [cancel_rev,← R_mul,cancel_rev,R_one]
theorem C_mul (j : Fin n) (p q : P (Fin m)) : C j (p*q) = C j p*C j q := by
  apply P.ext; intro x; by_cases e : x.2=j <;> simp [C_app,e]
@[simp] theorem C_one (j : Fin n) : C j (1:P (Fin m))=1 := by
  apply P.ext; intro x; simp [C_app]
@[simp] theorem C_rev (j : Fin n) (p : P (Fin m)) : (C j p).rev=C j p.rev := by
  apply P.mul_cancel_left (C j p)
  rw [cancel_rev,← C_mul,cancel_rev,C_one]
theorem R_sw (i : Fin m) (u v : Fin n) :
    R i (sw u v)=sw (i,u) (i,v) := by
  apply P.ext; rintro ⟨r,c⟩
  by_cases e : r=i
  · subst r
    by_cases a : c=u <;> by_cases b : c=v <;> simp [R_app,sw_def,a,b]
  simp [R_app,sw_def,e]

def Grid.swap (x : Grid m n) : Grid n m := (x.2,x.1)
@[simp] theorem Grid.swap_swap (x : Grid m n) : x.swap.swap=x := rfl

def tr (p : Board m n) : Board n m :=
  ⟨fun x => (p x.swap).swap,fun x => (p.rev x.swap).swap,
    by intro x; simp,by intro x; simp⟩
@[simp] theorem tr_tr (p : Board m n) : tr (tr p)=p := rfl
@[simp] theorem tr_one : tr (1:Board m n)=1 := rfl
@[simp] theorem tr_mul (p q : Board m n) : tr (p*q)=tr p*tr q := rfl
@[simp] theorem tr_rev (p : Board m n) : tr p.rev=(tr p).rev := rfl
@[simp] theorem tr_R (i : Fin m) (p : P (Fin n)) : tr (R i p)=C i p := rfl
@[simp] theorem tr_C (j : Fin n) (p : P (Fin m)) : tr (C j p)=R j p := rfl
@[simp] theorem tr_rows (A : Fin m → P (Fin n)) : tr (rows A)=cols A := rfl
@[simp] theorem tr_cols (A : Fin n → P (Fin m)) : tr (cols A)=rows A := rfl
theorem tr_sw (x y : Grid m n) : tr (sw x y)=sw x.swap y.swap := by
  apply P.ext; intro z
  change (sw x y z.swap).swap=_
  have h (x : Grid m n) : z.swap=x ↔ z=x.swap := by
    constructor <;> intro e
    · rw [← e]; rfl
    rw [e]; rfl
  simp only [sw_def,h]
  split <;> first | rfl | split <;> rfl

-- 词的每个叶子必须是一个合法单步；不能将整条线任意旋转计作一步。
inductive Unit : Board m n → Prop where
  | right (i : Fin m) (h : 2 ≤ n) : Unit (R i (rot h))
  | left (i : Fin m) (h : 2 ≤ n) : Unit (R i (rot h).rev)
  | down (j : Fin n) (h : 2 ≤ m) : Unit (C j (rot h))
  | up (j : Fin n) (h : 2 ≤ m) : Unit (C j (rot h).rev)

theorem Unit.rev {p : Board m n} (a : Unit p) : Unit p.rev := by
  cases a with
  | right i h => rw [R_rev]; exact .left i h
  | left i h => rw [R_rev,rev_rev]; exact .right i h
  | down j h => rw [C_rev]; exact .up j h
  | up j h => rw [C_rev,rev_rev]; exact .down j h

theorem Unit.transpose {p : Board m n} (a : Unit p) : Unit (tr p) := by
  cases a with
  | right i h => exact .down i h
  | left i h => exact .up i h
  | down j h => exact .right j h
  | up j h => exact .left j h

inductive Steps : Nat → Board m n → Prop where
  | nil : Steps 0 1
  | snoc {k : Nat} {p q : Board m n} (a : Steps k p) (b : Unit q) : Steps (k+1) (q*p)

variable {p q : Board m n}
theorem Steps.unit (a : Unit p) : Steps 1 p := .snoc .nil a
theorem Steps.cat (a : Steps k p) (b : Steps l q) : Steps (k+l) (q*p) := by
  induction b with
  | nil => exact a
  | @snoc l u v _ c ih => rw [assoc]; exact Steps.snoc ih c
theorem Steps.rev (a : Steps k p) : Steps k p.rev := by
  induction a with
  | nil => exact .nil
  | @snoc l u v _ b ih =>
    rw [Nat.add_comm,rev_mul]
    exact (Steps.unit b.rev).cat ih
theorem Steps.transpose (a : Steps k p) : Steps k (tr p) := by
  induction a with
  | nil => exact .nil
  | snoc _ b ih => exact .snoc ih b.transpose

def Short (k : Nat) (p : Board m n) := ∃ l, l ≤ k ∧ Steps l p
def Reachable (p : Board m n) := ∃ k, Steps k p

theorem Short.reach (h : Short k p) : Reachable p := by
  obtain ⟨l,_,u⟩ := h
  exact ⟨l,u⟩
theorem Short.empty (k : Nat) : Short k (1:Board m n) := ⟨0,Nat.zero_le _,.nil⟩
theorem Short.unit (a : Unit p) : Short 1 p := ⟨1,Nat.le_refl _,.unit a⟩
theorem Short.extend (a : Short k p) (h : k≤l) : Short l p := by
  obtain ⟨i,hi,u⟩ := a
  exact ⟨i,Nat.le_trans hi h,u⟩
theorem Short.mul (a : Short k p) (b : Short l q) : Short (k+l) (p*q) := by
  obtain ⟨i,hi,u⟩ := a
  obtain ⟨j,hj,v⟩ := b
  exact ⟨j+i,by omega,v.cat u⟩
theorem Short.rev (a : Short k p) : Short k p.rev := by
  obtain ⟨i,hi,u⟩ := a
  exact ⟨i,hi,u.rev⟩
theorem Short.transpose (a : Short k p) : Short k (tr p) := by
  obtain ⟨i,hi,u⟩ := a
  exact ⟨i,hi,u.transpose⟩

end Rect
#print axioms Rect.Steps.rev
#print axioms Rect.Short.mul
