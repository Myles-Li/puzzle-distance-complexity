-- SPDX-License-Identifier: MIT
-- 非空格点链的拼接、邻边与走向。局部坐标 x 向右、y 向上；顶点编号顺序为标签去向。
import PayerSlip
import GeoLocal
open ClearRows
namespace Geo.Comb
open Payer

def actual (n : Nat) (p : XY) : XY := ((n:Int)-p.2,p.1+1)
def localAt (n : Nat) (p : XY) : XY := (p.2-1,(n:Int)-p.1)

@[simp] theorem actual_local (n : Nat) (p : XY) : actual n (localAt n p)=p := by
  apply Prod.ext <;> simp [actual,localAt] <;> omega

@[simp] theorem local_actual (n : Nat) (p : XY) : localAt n (actual n p)=p := by
  apply Prod.ext <;> simp [actual,localAt] <;> omega

theorem actual_inj {n : Nat} {p q : XY} (eq : actual n p=actual n q) : p=q := by
  have := congrArg (localAt n) eq
  simpa using this

theorem actual_adj {n : Nat} {p q : XY} (e : Adj p q) : Adj (actual n p) (actual n q) := by
  simp only [Adj,actual] at e ⊢
  omega

theorem local_adj {n : Nat} {p q : XY} (e : Adj p q) : Adj (localAt n p) (localAt n q) := by
  simp only [Adj,localAt] at e ⊢
  omega

theorem flip_adj {p q : XY} (e : Adj p q) : Adj q p := by
  unfold Adj at *
  omega

structure Arc (a b : XY) where
  count : Nat
  point : Nat → XY
  positive : 0<count
  start : point 0=a
  stop : point (count-1)=b
  simple : ∀ i j, i<count → j<count → point i=point j → i=j
  link : ∀ i, i+1<count → Adj (point (i+1)) (point i)

namespace Arc
variable {a b c d v w : XY} (p : Arc a b) (q : Arc c d)

def Has (v : XY) := ∃ i, i<p.count ∧ p.point i=v
def Step (v w : XY) := ∃ i, i+1<p.count ∧ p.point i=v ∧ p.point (i+1)=w
def Apart := ∀ v, p.Has v → q.Has v → False
def Fits (n : Nat) := ∀ v, p.Has v → InBoard n (actual n v)

theorem has_first : p.Has a := ⟨0,p.positive,p.start⟩
theorem has_last : p.Has b := ⟨p.count-1,by have := p.positive;omega,p.stop⟩

def cat (edge : Adj c b) (diff : p.Apart q) : Arc a d where
  count := p.count+q.count
  point i := if i<p.count then p.point i else q.point (i-p.count)
  positive := by have := p.positive;omega
  start := by dsimp only;rw [if_pos p.positive,p.start]
  stop := by
    have := q.positive
    dsimp only
    rw [if_neg (by omega),show p.count+q.count-1-p.count=q.count-1 by omega,q.stop]
  simple := by
    intro i j hi hj eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact p.simple _ _ (by omega) (by omega) eq
    · exact False.elim (diff _ ⟨i,by omega,rfl⟩ ⟨j-p.count,by omega,eq.symm⟩)
    · exact False.elim (diff _ ⟨j,by omega,rfl⟩ ⟨i-p.count,by omega,eq⟩)
    have e := q.simple _ _ (by omega) (by omega) eq
    omega
  link := by
    intro i hi
    dsimp only
    by_cases e : i+1<p.count
    · rw [if_pos e,if_pos (by omega)]
      exact p.link _ e
    rw [if_neg e]
    by_cases f : i<p.count
    · rw [if_pos f,show i+1-p.count=0 by omega,q.start]
      have hit : p.point i=b := by rw [show i=p.count-1 by omega,p.stop]
      rwa [hit]
    rw [if_neg f,show i+1-p.count=i-p.count+1 by omega]
    exact q.link _ (by omega)

variable {p q}
theorem has_cat {edge : Adj c b} {diff : p.Apart q} :
    (p.cat q edge diff).Has v ↔ p.Has v ∨ q.Has v := by
  constructor
  · rintro ⟨i,hi,eq⟩
    simp only [cat] at hi eq
    split at eq
    · exact .inl ⟨_,by assumption,eq⟩
    exact .inr ⟨_,by omega,eq⟩
  rintro (⟨i,hi,eq⟩|⟨j,hj,eq⟩)
  · exact ⟨i,by simp only [cat];omega,by simp [cat,hi,eq]⟩
  exact ⟨p.count+j,by simp only [cat];omega,by
    simp only [cat,if_neg (by omega : ¬p.count+j<p.count)]
    rwa [show p.count+j-p.count=j by omega]⟩

theorem step_left {edge : Adj c b} {diff : p.Apart q} (s : p.Step v w) :
    (p.cat q edge diff).Step v w := by
  obtain ⟨i,hi,x,y⟩ := s
  exact ⟨i,by simp only [cat];omega,by simp [cat,show i<p.count by omega,x],by simp [cat,hi,y]⟩

theorem step_right {edge : Adj c b} {diff : p.Apart q} (s : q.Step v w) :
    (p.cat q edge diff).Step v w := by
  obtain ⟨i,hi,x,y⟩ := s
  refine ⟨p.count+i,by simp only [cat];omega,?_,?_⟩
  · simp only [cat,if_neg (by omega : ¬p.count+i<p.count)]
    rwa [show p.count+i-p.count=i by omega]
  simp only [cat,if_neg (by omega : ¬p.count+i+1<p.count)]
  rwa [show p.count+i+1-p.count=i+1 by omega]

variable (p) {n : Nat}

def close (fit : p.Fits n) (edge : Adj a b) : Ring n where
  count := p.count
  positive := p.positive
  point i := actual n (p.point i)
  fit := fun i hi => fit _ ⟨i,hi,rfl⟩
  simple := fun i j hi hj eq => p.simple i j hi hj (actual_inj eq)
  link := by
    intro i hi
    apply actual_adj
    split
    · exact p.link _ (by assumption)
    rwa [p.start,show i=p.count-1 by omega,p.stop]

variable {p}
theorem closed_step {fit : p.Fits n} {edge : Adj a b} (s : p.Step v w) :
    ∃ i, i<(p.close fit edge).count ∧ (p.close fit edge).point i=actual n v ∧
      (p.close fit edge).point ((p.close fit edge).next i)=actual n w := by
  obtain ⟨i,hi,x,y⟩ := s
  exact ⟨i,by simp only [close];omega,by simp [close,x],by simp [close,Ring.next,hi,y]⟩

theorem closed_has {fit : p.Fits n} {edge : Adj a b}
    (mem : (p.close fit edge).Image v) : p.Has (localAt n v) := by
  obtain ⟨i,hi,rfl⟩ := mem
  simp only [close,local_actual]
  exact ⟨_,hi,rfl⟩

#print axioms cat
#print axioms has_cat
#print axioms step_left
#print axioms step_right
#print axioms close
#print axioms closed_step
end Arc
end Geo.Comb
