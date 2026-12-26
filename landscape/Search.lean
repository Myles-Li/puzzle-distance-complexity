/-
SPDX-License-Identifier: MIT
有限分支单位图上的搜索接口。h 按公共正整数 scale 缩放。
-/
import Init
set_option maxHeartbeats 600000
namespace OptimalSearch

variable {X : Type}

inductive Walk (E : X → X → Prop) (start : X) : Nat → X → Prop where
  | root : Walk E start 0 start
  | snoc {k : Nat} {x y : X} (p : Walk E start k x) (e : E x y) :
      Walk E start (k+1) y

inductive Strict (E : X → X → Prop) (h : X → Nat) (scale C : Nat) (start : X) :
    Nat → X → Prop where
  | root (key : h start < scale*C) : Strict E h scale C start 0 start
  | snoc {k : Nat} {x y : X} (p : Strict E h scale C start k x) (e : E x y)
      (key : scale*(k+1)+h y < scale*C) : Strict E h scale C start (k+1) y

def Admissible (E : X → X → Prop) (h : X → Nat) (scale : Nat) (goal : X) :=
  ∀ x d, Walk E x d goal → h x ≤ scale*d

def Exact (E : X → X → Prop) (s t : X) (C : Nat) :=
  Walk E s C t ∧ ∀ k, Walk E s k t → C ≤ k

def Enumerates (E : X → X → Prop) (next : X → List X) :=
  ∀ x y, y ∈ next x ↔ E x y

variable {E : X → X → Prop} {s x y z : X} {k l C scale : Nat} {h : X → Nat}

theorem Walk.join (p : Walk E s k x) (q : Walk E x l y) : Walk E s (k+l) y := by
  induction q with
  | root => exact p
  | snoc _ e ih => exact .snoc ih e

theorem Walk.cons (e : E s x) (p : Walk E x k y) : Walk E s (k+1) y := by
  rw [Nat.add_comm]
  exact Walk.join (.snoc .root e) p

theorem Strict.walk (p : Strict E h scale C s k y) : Walk E s k y := by
  induction p with
  | root => exact .root
  | snoc _ e _ ih => exact .snoc ih e

theorem Strict.last (p : Strict E h scale C s k y) : scale*k+h y < scale*C := by
  cases p with
  | root h => simpa using h
  | snoc _ _ key => exact key

theorem Strict.first (p : Strict E h scale C s k y) : h s < scale*C := by
  induction p with
  | root h => exact h
  | snoc _ _ _ ih => exact ih

end OptimalSearch
