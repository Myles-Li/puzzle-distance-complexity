-- SPDX-License-Identifier: MIT
-- h 是最高一带的编号，带数为 h+1。两种圈互相接触只在隔列格，且其周围九格都在区域中。
import PayerLines
open ClearRows
namespace Geo.Comb

def floor (j i : Nat) : XY := (4*(i:Int)+9,8*(j:Int)+1)
def port (j i : Nat) : XY := (4*(i:Int)+9,8*(j:Int)+2)
def lower (j i : Nat) : XY := (4*(i:Int)+8,8*(j:Int)+2)
def hit (j i : Nat) : XY := (4*(i:Int)+8,8*(j:Int)+3)
def east (j i : Nat) : XY := (4*(i:Int)+9,8*(j:Int)+3)

def zone (k h : Nat) (v : XY) :=
  1≤v.1 ∧ v.1≤4*(k:Int)+6 ∧ 2≤v.2 ∧ v.2≤8*(h:Int)+6 ∧
    (v.1≤5 ∨ (2≤v.2%8 ∧ v.2%8≤6))

def red (k h : Nat) (v : XY) :=
  2≤v.1 ∧ v.1≤4*(k:Int)+4 ∧ 2≤v.2 ∧ v.2≤8*(h:Int)+5 ∧
  (v.1=2 → 4≤v.2) ∧ (v.1=3 → v.2=4 ∨ v.2=8*(h:Int)+5) ∧
  (v.1=5 → v.2%8=4 ∨ v.2%8=5) ∧
  (6≤v.1 → 2≤v.2%8 ∧ v.2%8≤5 ∧ (v.2%8=3 → v.1%2=0) ∧ (v.2%8=2 → v.1%4≠1))

def blue (k h : Nat) (v : XY) :=
  1≤v.1 ∧ v.1≤4*(k:Int)+6 ∧ 3≤v.2 ∧ v.2≤8*(h:Int)+6 ∧
  (v.1=2 → v.2=3 ∨ v.2=8*(h:Int)+6) ∧ (v.1=3 → v.2%8≤3 ∨ 6≤v.2%8) ∧
  (4≤v.1 → 3≤v.2%8 ∧ v.2%8≤6 ∧ (v.1<4*(k:Int)+6 → v.2%8=3 ∨ v.2%8=6))

def central (k h : Nat) (v : XY) :=
  4≤v.1 ∧ v.1≤4*(k:Int)+4 ∧ 3≤v.2 ∧ v.2≤8*(h:Int)+5 ∧
    v.1%2=0 ∧ (v.2%8=3 ∨ (v.1=4 ∧ v.2%8=6))

structure Room (n k h : Nat) (e : Int) : Prop where
  enough : 1≤k
  left : 4*k+8≤n
  low : 1≤e
  high : 8*(h:Int)+8+e≤n

variable {n k h j i : Nat} {x y v w : XY} {e : Int}

theorem red_in (p : red k h v) : zone k h v := by unfold zone;unfold red at p;omega
theorem blue_in (p : blue k h v) : zone k h v := by unfold zone;unfold blue at p;omega

theorem meet (p : red k h v) (s : blue k h v) : central k h v := by
  unfold red at p
  unfold blue at s
  unfold central
  omega

theorem central_gap (p : central k h v) (s : central k h w) : ¬ Adj v w := by
  unfold central at p s
  unfold Adj
  omega

theorem buffer (p : central k h v) (dx : v.1-1≤w.1 ∧ w.1≤v.1+1)
    (dy : v.2-1≤w.2 ∧ w.2≤v.2+1) : zone k h w := by
  unfold central at p
  unfold zone
  omega

theorem port_here (hj : j≤h) (hi : i<k) : zone k h (port j i) := by
  simp only [zone,port]
  omega

theorem port_clear (j i k h : Nat) : ¬red k h (port j i) ∧ ¬blue k h (port j i) := by
  simp only [red,blue,port]
  omega

theorem floor_off (j i k h : Nat) : ¬zone k h (floor j i) := by
  simp only [zone,floor]
  omega

theorem Room.valid (r : Room n k h e) (inside : zone k h v) :
    InBoard n (actual n v) ∧ actual n v≠((n:Int),(n:Int)) ∧ e<(actual n v).1 := by
  obtain ⟨_,wide,lo,high⟩ := r
  unfold zone at inside
  simp only [actual,InBoard,ne_eq,Prod.mk.injEq]
  omega

#print axioms meet
#print axioms central_gap
#print axioms buffer
#print axioms port_clear
#print axioms Room.valid
end Geo.Comb
