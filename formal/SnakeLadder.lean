-- SPDX-License-Identifier: MIT
-- 先处理最下方的一对横行，再向上递归。在两侧用竖直短段相接。
import SnakeSweep
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1300000
variable {p q : Pos} {r : Int} {i j m a N : Nat}

def row (j : Nat) : Int := 10+9*(j:Int)
def low (a : Nat) : Int := 1+18*(a:Int)
def ladd (N m : Nat) : Nat → List Pos
  | 0 => []
  | a+1 => pair (low (a+1)) N m ++ ladd N m a

theorem ascend (width : 9*m+3≤N) (a : Nat) :
    Trail (low a,1) (ladd N m a) (1,1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e := pair_go (low (a+1)) width
    rw [show low (a+1)-18=low a by unfold low; omega] at e
    exact e.join ih

theorem frame (width : 9*m+3≤N) (h : p∈ladd N m a) :
    1<p.1 ∧ p.1≤low a ∧ 1≤p.2 ∧ p.2<N ∧
      (p.2=1 ∨ p.2=(N:Int)-1 ∨ ∃ j,j<2*a ∧ p∈bars (row j) N m) := by
  induction a with
  | zero => contradiction
  | succ a ih =>
    rcases memJoin.mp h with s|s
    · obtain ⟨u,v,w,x,y⟩ := pair_box width s
      refine ⟨by unfold low at u; omega,v,w,x,?_⟩
      rcases y with eq|eq|b|b
      · exact .inl eq
      · exact .inr (.inl eq)
      · have eq : row (2*a+1)=low (a+1) := by unfold row low; omega
        exact .inr (.inr ⟨2*a+1,by omega,eq.symm ▸ b⟩)
      have eq : row (2*a)=low (a+1)-9 := by unfold row low; omega
      exact .inr (.inr ⟨2*a,by omega,eq.symm ▸ b⟩)
    obtain ⟨u,v,w,x,y⟩ := ih s
    refine ⟨u,by unfold low at *; omega,w,x,?_⟩
    rcases y with b|b|⟨j,t,z⟩
    · exact .inl b
    · exact .inr (.inl b)
    exact .inr (.inr ⟨j,by omega,z⟩)

theorem ladd_ok (width : 9*m+3≤N) (a : Nat) : Distinct (ladd N m a) := by
  induction a with
  | zero => trivial
  | succ a ih =>
    refine cleanJoin (pair_ok _ width) ih ?_
    intro p h g
    have x := (pair_box width h).1
    have y := (frame width g).2.1
    unfold low at x y; omega

theorem ladd_mem (ht : j<2*a) (h : p∈bars (row j) N m) :
    p∈ladd N m a := by
  induction a with
  | zero => contradiction
  | succ a ih =>
    rw [ladd,memJoin]
    by_cases t : j<2*a
    · exact .inr (ih t)
    apply Or.inl
    by_cases mid : j=2*a
    · have e : row j=low (a+1)-9 := by unfold row low; omega
      rw [e] at h
      exact memJoin.mpr (.inr (memJoin.mpr
        (.inl (List.mem_cons_of_mem _ (in_rev.mpr h)))))
    have e : row j=low (a+1) := by unfold row low; omega
    rw [e] at h
    exact memJoin.mpr (.inl (memJoin.mpr (.inl (List.mem_cons_of_mem _ h))))

theorem ladd_post (N : Nat) (ht : j<2*a) (lt : i<m) :
    post (row j) i∈ladd N m a :=
  ladd_mem ht (memJoin.mpr (.inl (rack_post _ lt)))
end MDStair.Snake
#print axioms MDStair.Snake.ladd_post

