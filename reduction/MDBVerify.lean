-- SPDX-License-Identifier: MIT
import MDVCount
import MDBudget
/-!
验证器直接读取标准滑块盘上的位置表。显式计量牌号枚举、曼哈顿求和、方向串长度、
每牌的轨迹扫描和空格的合法性检查。表的输入承诺为完整合法的盘。
-/
namespace MDBudget.Test
open MDJoin.Arrow ClearRows Parking Belt.Reversed OptimalSearch
set_option maxHeartbeats 1000000

/-- 不重新复制递归尾表，线性生成牌号。 -/
def interval (n : Nat) : (i k : Nat) → i+k≤n → Bill (List (Fin n))
  | _,0,_ => ⟨[],1⟩
  | i,k+1,h =>
    let r := interval n (i+1) k (by omega)
    ⟨⟨i,by omega⟩::r.val,r.time+1⟩

theorem interval_ok (n i k : Nat) (h : i+k≤n) :
    (interval n i k h).val=(Belt.indices k).map
      (fun j => (⟨i+j.val,by omega⟩ : Fin n)) ∧
    (interval n i k h).time=k+1 := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨v,t⟩ := ih (i+1) (by omega)
    simp only [interval,v,t,Belt.indices,List.map_cons,List.map_map,Nat.add_zero,and_true]
    congr 2
    funext j
    apply Fin.ext
    simp only [Function.comp_apply,Fin.val_succ]
    omega

def labels (n : Nat) := interval (n*n-1) 0 (n*n-1) (by omega)

theorem labels_ok (n : Nat) :
    (labels n).val=Geo.labels n ∧ (labels n).time=n*n-1+1 := by
  obtain ⟨h,k⟩ := interval_ok (n*n-1) 0 (n*n-1) (by omega)
  refine ⟨?_,k⟩
  rw [labels,h,Geo.labels]
  simp

variable {n : Nat} {X : Normal n}

def mass (n : Nat) (X : Normal n) : List (Number n) → Bill Nat
  | [] => ⟨0,1⟩
  | i::l =>
    let r := mass n X l
    ⟨Geo.weight (rowGoal n) X i+r.val,r.time+2⟩

theorem mass_ok (n : Nat) (X : Normal n) (is : List (Number n)) :
    (mass n X is).val=Geo.manhattan is (rowGoal n) X ∧
    (mass n X is).time=2*is.length+1 := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    simp only [mass,List.length_cons,Nat.mul_succ,ih.1,ih.2]
    exact ⟨rfl,trivial⟩

theorem reach (h : Belt.Solid n X) : Geo.score n X ≤ 2*(n-1)*(n*n-1) := by
  have bound (i : Number n) : Geo.weight (rowGoal n) X i≤2*(n-1) := by
    have tile := h.1.labeled i
    have goal := (cell_inside n i).1
    simp only [Geo.weight,rowGoal,Geo.md,InBoard] at *
    omega
  have all (is : List (Number n)) :
      Geo.manhattan is (rowGoal n) X ≤ 2*(n-1)*is.length := by
    induction is with
    | nil => exact Nat.zero_le _
    | cons i is ih =>
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (bound i) ih
  have h₀ := all (Geo.labels n)
  rwa [Geo.labels,Belt.index_size] at h₀


def priced (n : Nat) (X : Normal n) : Bill Nat :=
  (labels n).bind (mass n X)

theorem priced_ok (n : Nat) (X : Normal n) :
    (priced n X).val=Geo.score n X ∧ (priced n X).time=3*(n*n-1)+3 := by
  unfold priced Bill.bind
  dsimp only
  rw [(labels_ok n).1,(labels_ok n).2,(mass_ok _ _ _).1,(mass_ok _ _ _).2,
    Geo.labels,Belt.index_size]
  exact ⟨rfl,by omega⟩

def testAt (n : Nat) (X : Normal n) (k : Nat) (ds : List Dir) : Bill Bool :=
  let l := labels n
  let r := table n X ds l.val
  ⟨decide (ds.length=k) && r.out,l.time+r.time+ds.length+2⟩

def rate (n d : Nat) := n*n-1+1+(d+1+(n*n-1)*(d+2))+d+2

theorem testAt_ok (full : Belt.Solid n X) (k : Nat) (ds : List Dir) :
    ((testAt n X k ds).val=true ↔ Moves n X ds (rowGoal n) ∧ ds.length=k) ∧
    (testAt n X k ds).time=rate n ds.length := by
  obtain ⟨v,t⟩ := timed full ds
  simp only [testAt,(labels_ok n).1,(labels_ok n).2,t,v,Bool.and_eq_true,
    decide_eq_true_eq,rate,and_comm,and_self]

def testM (n : Nat) (X : Normal n) (ds : List Dir) :=
  (priced n X).bind (fun k => testAt n X k ds)

theorem testM_ok (full : Belt.Solid n X) (ds : List Dir) :
    ((testM n X ds).val=true ↔ Moves n X ds (rowGoal n) ∧ ds.length=Geo.score n X) ∧
    (testM n X ds).time=3*(n*n-1)+3+rate n ds.length+1 := by
  simp only [testM,Bill.bind,(priced_ok _ _).1,(priced_ok _ _).2,
    (testAt_ok full _ _).1,(testAt_ok full _ _).2,and_self]

#print axioms reach
#print axioms testM_ok


end MDBudget.Test
