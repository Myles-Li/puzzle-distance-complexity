/-
SPDX-License-Identifier: MIT
匹配的能垒阶。逃离更低估价与抵达目标两个问题的最坏必要额外高度均为 Θ(n)。
-/
import BasinUpper
open Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1050000
variable {n R B d N : Nat} {S x : Normal n}

def Solvable (n : Nat) (x : Normal n) :=
  Filled n x ∧ ∃ k, Walk (RealEdge n) x k (rowGoal n)

def Escape (n B : Nat) (x : Normal n) :=
  ∃ y k, score n y<score n x ∧ Under n (score n x+B+1) x k y

def EscapeBound (n B : Nat) :=
  ∀ x, Solvable n x → x≠rowGoal n → Escape n B x

def SolveBound (n B : Nat) :=
  ∀ x, Solvable n x →
    ∃ k, k≤2*n+2816*n*(n*n-1) ∧ Under n (score n x+B+1) x k (rowGoal n)

theorem solves_escape (h : SolveBound n B) : EscapeBound n B := by
  intro x ok diff
  obtain ⟨k,_,path⟩ := h x ok
  have ne : score n x≠0 := by
    intro eq
    apply diff
    have full : Filled n (rowGoal n) := by
      have pos := ok.1.1.blank
      unfold ClearRows.InBoard at pos
      exact goal_full (by omega)
    exact zero_move full ok.1.1 eq
  exact ⟨_,_,by rw [zero_score]; omega,path⟩

theorem Trap.solvable (a : Trap n R d S x) : Solvable n x := by
  obtain ⟨ok,k,p⟩ := a.reachable
  exact ⟨ok,k,reverse_path p⟩

theorem Trap.no_escape (a : Trap n R d S x) (low : B<R) : ¬Escape n B x := by
  rintro ⟨y,k,lower,path⟩
  have diff : y≠x := by intro eq; rw [eq] at lower; omega
  have := a.isolation y k (path.weaken (by omega)) diff
  omega

theorem matching_barriers (big : 512≤n) :
    let q := n/256
    let N := multiplicity q
    let R := barrier n
    2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧ Family n R (depth q) N ∧
    SolveBound n (2818*n) ∧ EscapeBound n (2818*n) ∧
    ∀ B, EscapeBound n B → R≤B := by
  obtain ⟨pos,exp,large,_,_,_,family⟩ := fixed_landscape big
  have all : SolveBound n (2818*n) := fun _ ok => universal (by omega) ok.1 ok.2
  refine ⟨exp,large,family,all,solves_escape all,?_⟩
  intro charge bound
  obtain ⟨_,_,_,_,_,traps,_⟩ := family
  have a := traps ⟨0,pos⟩
  exact Nat.le_of_not_lt (fun low => a.no_escape low (bound _ a.solvable a.unsolved))

#print axioms matching_barriers
#print axioms solves_escape
end Geo.Basin
