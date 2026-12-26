/-
SPDX-License-Identifier: MIT
过峰之后，最短解的有序前缀唯一确定整条解。每个剩余深度各有 P 个历史。
注意同一盘面可能被不同历史反复到达，树计数与区间计数因此不同。
-/
import TinyEarlyPaths
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {L M A B : List (Normal n)}

def AtDepth (n k : Nat) (L : List (Normal n)) := Short L ∧ L.length=k

theorem earlier_same {X : Type} {a b c d l m : List X}
    (a1 : a++b=l) (c1 : c++d=m)
    (common : ∃ x y z, x++y=l ∧ x++z=m ∧ a.length≤x.length)
    (len : a.length=c.length) : a=c := by
  obtain ⟨x,y,z,r,s,short⟩ := common
  have p := a1.trans r.symm
  have q := c1.trans s.symm
  clear a1 c1 r s
  induction a generalizing x c with
  | nil => cases c <;> simp at len ⊢
  | cons u a ih =>
    cases x with
    | nil => simp at short
    | cons w x =>
      cases c with
      | nil => simp at len
      | cons v c =>
        simp only [List.cons_append,List.cons.injEq,List.length_cons] at p q short len
        rw [p.1,q.1,ih (c:=c) (x:=x) (by omega) (by omega) p.2 q.2]

theorem extend_unique (big : 3≤n) (one : Solution A) (two : Solution B)
    (l : ∃ r, L++r=A) (m : ∃ r, L++r=B) (large : D n≤L.length) : A=B := by
  obtain ⟨x,sx,u⟩ := (through_iff big).1 one
  obtain ⟨y,_,v⟩ := (through_iff big).1 two
  have same : x=y := by
    obtain ⟨a,b,p,_,i,_,e⟩ := u
    obtain ⟨c,d,q,_,j,_,f⟩ := v
    obtain ⟨r,h⟩ := l
    obtain ⟨s,g⟩ := m
    have eq := earlier_same e f ⟨L,r,s,h,g,by omega⟩ (by omega)
    subst c
    exact p.fixed q
  subst y
  exact same_trace big sx u v

theorem depth_count (big : 3≤n) (long : D n≤k) (early : k<2*D n+4) :
    Count (AtDepth n k) (peaks n) := by
  apply (exact_paths big).relation (fun A L => ∃ m, L++m=A)
  · intro a h
    obtain ⟨p,len⟩ := h
    obtain ⟨l,r,x,u,v,e,q⟩ := p.cut k (by unfold D at *;omega)
    have size := congrArg List.length q
    rw [List.length_append] at size
    exact ⟨l,⟨⟨_,_,u,v.walk,by unfold D at *;omega,by unfold D at *;omega⟩,e⟩,r,q⟩
  · rintro l ⟨⟨x,b,p,q,e,_⟩,_⟩
    obtain ⟨m,v,i⟩ := record q
    refine ⟨l++m,⟨p.join v,?_⟩,m,rfl⟩
    rw [List.length_append,i,e]
    unfold D;omega
  · rintro _ _ _ _ a b ⟨_,rfl⟩ ⟨_,q⟩
    exact same_head q.symm (a.2.trans b.2.symm)
  exact fun _ _ _ a b h l m => extend_unique big a b l m (by rw [h.2];exact long)

def Later (n d : Nat) (L : List (Normal n)) :=
  Short L ∧ D n<L.length ∧ L.length≤D n+d

theorem later_count (big : 3≤n) (stop : k≤D n+3) : Count (Later n k) (k*peaks n) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact Count.none (fun _ h => by obtain ⟨_,a,b⟩ := h;omega)
  | succ k ih =>
    have h := ih (by omega)
    have j := depth_count (k:=D n+(k+1)) big (by omega) (by omega)
    have full := h.union j (fun _ a b => by obtain ⟨_,_,cut⟩ := a;have := b.2;omega)
    rw [Nat.succ_mul]
    apply full.matching
    intro l
    unfold Later AtDepth
    constructor
    · rintro ⟨a,b,c⟩
      by_cases late : l.length≤D n+k
      · exact .inl ⟨a,b,late⟩
      exact .inr ⟨a,by omega⟩
    rintro (⟨a,b,c⟩|⟨a,c⟩) <;> exact ⟨a,by omega,by omega⟩

def prefixes (n : Nat) := arms n+(D n+3)*peaks n

theorem prefix_count (big : 3≤n) : Count (Short (n:=n)) (prefixes n) := by
  have full := (first_count big).union (later_count big (Nat.le_refl (D n+3)))
    (fun _ a b => Nat.not_lt_of_le a.2 b.2.1)
  apply full.matching
  intro l
  constructor
  · intro h
    by_cases cut : l.length≤D n
    · exact .inl ⟨h,cut⟩
    refine .inr ⟨h,by omega,?_⟩
    obtain ⟨_,_,_,_,a,b⟩ := h
    omega
  exact fun h => h.elim (fun a => a.1) (fun a => a.1)

#print axioms prefix_count
end Geo.Basin.Tiny

