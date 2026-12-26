-- SPDX-License-Identifier: MIT
-- 下边界是唯一经过主问题的段。向左时从关口右格向上折返一格。
import SnakeLadder
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1100000
variable {p q : Pos} {n N : Nat}

structure Fit (n N : Nat) : Prop where
  pos : 0<n
  big : 64≤N
  small : 4*n≤N

def main (n N : Nat) : Pos := ((N:Int)-1,(n:Int)+1)
def bends (n N : Nat) : List Pos :=
  [(N,(n:Int)+2),((N:Int)-1,(n:Int)+2),main n N]

def floor (n N : Nat) :=
  west N N (N-n-2) ++ (bends n N ++ west N ((n:Int)+1) n)

theorem bent (n N : Nat) :
    Trail (N,(n:Int)+2) (bends n N) (N,(n:Int)+1) := by
  simp [bends,main,Trail,Chain,Adj] <;> omega

theorem floor_path (f : Fit n N) :
    Trail (corner N) (floor n N) (N,1) := by
  have small := f.small
  have big := f.big
  have x := west_go N N (N-n-2)
  have y := west_go N ((n:Int)+1) n
  rw [show (N:Int)-↑(N-n-2)=n+2 by omega] at x
  rw [show (n:Int)+1-n=1 by omega] at y
  exact x.join ((bent _ _).join y)

theorem floor_box (f : Fit n N) (h : p∈floor n N) :
    (N:Int)-1≤p.1 ∧ p.1≤N ∧ 1<p.2 ∧ p.2≤N ∧
     (p.1=N ∨ p.2=(n:Int)+1 ∨ p.2=(n:Int)+2) ∧
     (p.2=N → p.1=N) := by
  obtain ⟨pn,big,small⟩ := f
  rcases memJoin.mp h with x|x
  · have := west_box x; omega
  rcases memJoin.mp x with y|y
  · obtain ⟨r,c⟩ := p
    simp [bends,main] at y; dsimp; omega
  have := west_box y; omega

theorem floor_ok (f : Fit n N) : Distinct (floor n N) := by
  have h : Distinct (bends n N) := by simp [bends,main,Distinct] <;> omega
  refine cleanJoin (west_ok _ _ _) (cleanJoin h (west_ok _ _ _) ?_) ?_
  · rintro ⟨r,c⟩ m k
    have a := west_box k
    simp [bends,main] at m; dsimp at a; omega
  rintro ⟨r,c⟩ m k
  have a := west_box m
  have := f.small
  have := f.big
  dsimp at a
  rcases memJoin.mp k with x|x
  · simp [bends,main] at x; omega
  have b := west_box x; dsimp at b; omega

theorem floor_two (f : Fit n N) :
    ∃ l, floor n N=corner N::head N::l := by
  have s := f.small
  have b := f.big
  obtain ⟨t,e⟩ : ∃ t,N-n-2=t+2 := ⟨N-n-4,by omega⟩
  rw [floor,e,west,run,run,List.cons_append,List.cons_append]
  simp [corner,MDStair.head]

theorem floor_main (n N) : main n N∈floor n N :=
  memJoin.mpr (.inr (memJoin.mpr (.inl (by simp [bends]))))

def rows (N : Nat) := N/28
def cols (N : Nat) := N/10

theorem Fit.space (f : Fit n N) :
    9*cols N+3≤N ∧ low (rows N)+6<(N:Int)-n ∧ 1<low (rows N) := by
  obtain ⟨_,v,w⟩ := f
  unfold low rows cols; omega

theorem capacity (big : 64≤N) :
    N*N≤256*(2*rows N*cols N) := by
  have left : N≤42*rows N := by unfold rows; omega
  have right : N≤12*cols N := by unfold cols; omega
  have mul := Nat.mul_le_mul left right
  rw [Nat.mul_mul_mul_comm] at mul
  rw [Nat.mul_assoc 2,←Nat.mul_assoc 256]
  exact Nat.le_trans mul (Nat.mul_le_mul_right _ (by decide))

end MDStair.Snake
#print axioms MDStair.Snake.capacity

