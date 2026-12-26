-- SPDX-License-Identifier: MIT
-- 阶梯环的公共接口。物理坐标 (行,列) 从一计，初末空格为 (N,N)。
import PadOne
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad

def place (n : Nat) (o p : Pos) : Pos := (p.1+o.1-n,p.2+o.2-n)
def undo (n : Nat) (o p : Pos) : Pos := (p.1+n-o.1,p.2+n-o.2)
def Old (n : Nat) (o p : Pos) := InBoard n (undo n o p)
def Core (n : Nat) (o p : Pos) := Old n o p ∧ p≠o
def Near (k n : Nat) (o z : Pos) := ∃ p, Old n o p ∧ Geo.md p z≤k+2
instance (n : Nat) (o p : Pos) : Decidable (Old n o p) := by
  unfold Old InBoard; infer_instance
instance (n : Nat) (o p : Pos) : Decidable (Core n o p) := by
  unfold Core; infer_instance

def head (N : Nat) : Pos := ((N:Int),(N:Int)-1)
def tail (N : Nat) : Pos := ((N:Int)-1,(N:Int))
def diag (N : Nat) : Pos := ((N:Int)-1,(N:Int)-1)

def Chain (p : Pos) : List Pos → Pos → Prop
  | [],q => Adj p q
  | x::xs,q => Adj p x ∧ Chain x xs q

structure Ring {k : Nat} (n : Fin k → Nat) (N : Nat) (radius : Nat := k) where
  o : Fin k → Pos
  cells : List Pos
  positive : 1≤k
  sides : ∀ i, 0<n i
  big : 2≤N
  ends : ∃ l, cells=head N::(l++[tail N])
  route : Chain (corner N) cells (corner N)
  clean : Distinct (corner N::cells)
  valid : ∀ p, p∈cells → InBoard N p
  gates : ∀ i, o i∈cells
  fits : ∀ i p, Old (n i) (o i) p → InBoard N p ∧ p≠corner N
  avoid : ∀ i p, p∈corner N::diag N::cells → ¬Core (n i) (o i) p
  sep : ∀ i j z, Near radius (n i) (o i) z → Near radius (n j) (o j) z → i=j

-- 蛇形环的零号关口放原盘，其余关口各放一个三阶小盘。
def Snake.sizes (n t : Nat) (i : Fin (t+1)) : Nat :=
  if i.val=0 then n else 3

def span (k D : Nat) := (k+1)*D+1
end MDStair
