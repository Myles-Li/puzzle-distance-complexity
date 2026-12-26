-- SPDX-License-Identifier: MIT
-- 坐标都是全盘从一开始的行号、列号。第一圈每八个编号含一次折返，第二圈为外框。
import PayerLoop
open ClearRows
namespace Geo.Payer
set_option maxHeartbeats 1200000

def area (n k : Nat) (v : XY) :=
  (n:Int)-5≤v.1 ∧ v.1<(n:Int) ∧ 2≤v.2 ∧ v.2≤4*(k:Int)+3

def entry (n i : Nat) : XY := ((n:Int)-1,4*(i:Int)+6)
def floorAt (n i : Nat) : XY := ((n:Int),4*(i:Int)+6)
def below (n i : Nat) : XY := ((n:Int)-1,4*(i:Int)+5)
def cross (n i : Nat) : XY := ((n:Int)-2,4*(i:Int)+5)
def near (n i : Nat) : XY := ((n:Int)-2,4*(i:Int)+6)

def first (n k i : Nat) : XY :=
  if i+1<8*k then
    let a := ((i/8:Int))*4
    let b := (i%8:Int)
    if b≤2 then ((n:Int)-3+b,a+3)
    else if b≤4 then ((n:Int)-1,a+b+1)
    else if b≤6 then ((n:Int)+3-b,a+5)
    else ((n:Int)-3,a+6)
  else ((n:Int)-4,12*(k:Int)-i)

def second (n k i : Nat) : XY :=
  if i<4*k+2 then ((n:Int)-2,(i:Int)+2)
  else if i<4*k+4 then ((n:Int)+4*k-1-i,4*(k:Int)+3)
  else if i<8*k+6 then ((n:Int)-5,8*(k:Int)+7-i)
  else ((n:Int)+i-(8*(k:Int)+10),2)

variable {n k i j : Nat}

theorem first_bounds (hi : i<12*k-2) :
    (n:Int)-4≤(first n k i).1 ∧ (first n k i).1<n ∧
    3≤(first n k i).2 ∧ (first n k i).2≤4*(k:Int)+1 ∧
    ((first n k i).1=(n:Int)-2 → (first n k i).2%2=1) := by
  unfold first
  dsimp only
  repeat' first | split | simp only <;> omega

theorem second_bounds (hi : i<8*k+8) :
    area n k (second n k i) ∧ (second n k i).1≤(n:Int)-2 ∧
      ((n:Int)-4≤(second n k i).1 → 3≤(second n k i).2 →
        (second n k i).2≤4*(k:Int)+1 → (second n k i).1=(n:Int)-2) := by
  unfold area second
  repeat' first | split | (simp only [imp_true_iff,and_true,true_and] <;> omega)

theorem first_unique
    (eq : first n k i=first n k j) : i=j := by
  unfold first at eq
  dsimp only at eq
  repeat' first | split at eq | simp only [Prod.mk.injEq] at eq <;> omega

theorem second_unique (hi : i<8*k+8) (hj : j<8*k+8)
    (eq : second n k i=second n k j) : i=j := by
  unfold second at eq
  repeat' first | split at eq | simp only [Prod.mk.injEq] at eq <;> omega

theorem first_no_gate : first n k i≠entry n j := by
  intro eq
  unfold first entry at eq
  dsimp only at eq
  repeat' first | split at eq | simp only [Prod.mk.injEq] at eq <;> omega

#print axioms first_bounds
#print axioms second_bounds
#print axioms first_unique
#print axioms second_unique
#print axioms first_no_gate

theorem first_link (hi : i<12*k-2) :
    Adj (first n k (if i+1<12*k-2 then i+1 else 0)) (first n k i) := by
  split
  · unfold first
    dsimp only
    repeat' first | split | (unfold Adj; simp only [and_true,true_and] <;> omega)
  unfold first
  dsimp only
  repeat' first | split | (unfold Adj; simp only [and_true,true_and] <;> omega)

theorem second_link (hk : 1≤k) (hi : i<8*k+8) :
    Adj (second n k (if i+1<8*k+8 then i+1 else 0)) (second n k i) := by
  split
  · unfold second
    repeat' first | split | (unfold Adj; simp only [and_true,true_and] <;> omega)
  unfold second
  repeat' first | split | (unfold Adj; simp only [and_true,true_and] <;> omega)

#print axioms first_link
#print axioms second_link

-- MARKER
end Geo.Payer
