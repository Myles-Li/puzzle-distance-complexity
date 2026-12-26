-- SPDX-License-Identifier: MIT
-- 两端不列入行带。横行和纵行都是含起格、不含终格的直段。
import SnakeRack
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 950000
variable {p q x : Pos} {r a b : Int} {i j m d N : Nat} {l : List Pos}

def east (r a : Int) (d : Nat) := run (fun i => (r,a+i)) d
def west (r a : Int) (d : Nat) := run (fun i => (r,a-i)) d
def upLine (r a : Int) (d : Nat) := run (fun i => (r-i,a)) d
def downLine (r a : Int) (d : Nat) := run (fun i => (r+i,a)) d

theorem east_go (r a : Int) (d : Nat) : Trail (r,a) (east r a d) (r,a+d) := by
  simpa [east] using (run_trail (fun i => (r,a+i)) (fun j => by simp [Adj] <;> omega) d)

theorem east_ok (r a : Int) (d : Nat) : Distinct (east r a d) := by
  exact run_clean (fun i => (r,a+i)) (fun i j h => by simp only [Prod.mk.injEq] at h; omega) _

theorem east_box (h : p∈east r a d) : p.1=r ∧ a≤p.2 ∧ p.2<a+d := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  dsimp only
  omega

theorem west_go (r a : Int) (d : Nat) : Trail (r,a) (west r a d) (r,a-d) := by
  simpa [west] using (run_trail (fun i => (r,a-i)) (fun j => by simp [Adj] <;> omega) d)

theorem west_ok (r a : Int) (d : Nat) : Distinct (west r a d) := by
  exact run_clean (fun i => (r,a-i)) (fun i j h => by simp only [Prod.mk.injEq] at h; omega) _

theorem west_box (h : p∈west r a d) : p.1=r ∧ a-d<p.2 ∧ p.2≤a := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  dsimp only
  omega

theorem upLine_go (r a : Int) (d : Nat) : Trail (r,a) (upLine r a d) (r-d,a) := by
  simpa [upLine] using (run_trail (fun i => (r-i,a)) (fun j => by simp [Adj] <;> omega) d)

theorem upLine_ok (r a : Int) (d : Nat) : Distinct (upLine r a d) := by
  exact run_clean (fun i => (r-i,a)) (fun i j h => by simp only [Prod.mk.injEq] at h; omega) _

theorem upLine_box (h : p∈upLine r a d) : p.2=a ∧ r-d<p.1 ∧ p.1≤r := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  dsimp only
  omega

theorem downLine_go (r a : Int) (d : Nat) : Trail (r,a) (downLine r a d) (r+d,a) := by
  simpa [downLine] using (run_trail (fun i => (r+i,a)) (fun j => by simp [Adj] <;> omega) d)

theorem downLine_ok (r a : Int) (d : Nat) : Distinct (downLine r a d) := by
  exact run_clean (fun i => (r+i,a)) (fun i j h => by simp only [Prod.mk.injEq] at h; omega) _

theorem downLine_box (h : p∈downLine r a d) : p.2=a ∧ r≤p.1 ∧ p.1<r+d := by
  obtain ⟨i,t,rfl⟩ := run_mem.mp h
  dsimp only
  omega

def bars (r : Int) (N m : Nat) :=
  rack r m ++ east r (slot m-2) (N-3-9*m)

theorem bars_go (r : Int) (width : 9*m+3≤N) :
    Trail (r,2) (bars r N m) (r,(N:Int)-1) := by
  have h := (rack_go r m).join (east_go r (slot m-2) (N-3-9*m))
  rw [show slot m-2+(↑(N-3-9*m):Int)=(N:Int)-1 by unfold slot; omega] at h
  exact h

theorem bars_ok (r : Int) (N m : Nat) : Distinct (bars r N m) := by
  refine cleanJoin (rack_clean _ _) (east_ok _ _ _) ?_
  intro z s t
  have := rack_box s
  have := east_box t
  omega

theorem bars_box (width : 9*m+3≤N) (h : p∈bars r N m) :
    2≤p.2 ∧ p.2<(N:Int)-1 ∧ r-1≤p.1 ∧ p.1≤r ∧
      (p.1=r ∨ ∃ i, i<m ∧ Dot r i p) := by
  rcases memJoin.mp h with x|x
  · obtain ⟨i,t,u⟩ := rack_hit x
    obtain ⟨l,v,b⟩ := unit_hit u
    refine ⟨?_,?_,?_,?_,.inr ⟨i,t,b⟩⟩ <;> unfold slot at l v <;> unfold Dot at b <;> omega
  obtain ⟨b,l,u⟩ := east_box x
  unfold slot at l u
  exact ⟨by omega,by omega,by omega,by omega,.inl b⟩

end MDStair.Snake

