-- SPDX-License-Identifier: MIT
-- 一行由宽九格的小段组成。每遇一座关口就上绕一格，保证窗口内部不被外环经过。
import MDStairTrail
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1100000
variable {p q x : Pos} {r a b : Int} {i j m d N : Nat} {l : List Pos}

def slot (i : Nat) : Int := 4+9*(i:Int)
def lap (r : Int) (i : Nat) := (r,slot i-2)
def post (r : Int) (i : Nat) := (r-1,slot i)
def unit (r : Int) (i : Nat) : List Pos :=
  let x := slot i
  [(r,x-2),(r,x-1),(r,x),(r-1,x),(r-1,x+1),(r,x+1),
   (r,x+2),(r,x+3),(r,x+4),(r,x+5),(r,x+6)]

def rack (r : Int) : Nat → List Pos
  | 0 => []
  | i+1 => rack r i ++ unit r i

theorem unit_go (r : Int) (i : Nat) : Trail (lap r i) (unit r i) (lap r (i+1)) := by
  have shift : slot (i+1)=slot i+9 := by unfold slot; omega
  simp [unit,lap,Trail,Chain,Adj,shift]
  repeat' first | apply And.intro | omega

theorem unit_clean (r : Int) (i : Nat) : Distinct (unit r i) := by
  simp [unit,Distinct]
  repeat' first | apply And.intro | intro hh | omega

def Dot (r : Int) (i : Nat) (p : Pos) :=
  p.1=r ∨ (p.1=r-1 ∧ (p.2=slot i ∨ p.2=slot i+1))

theorem unit_hit (h : p∈unit r i) :
    slot i-2≤p.2 ∧ p.2<slot i+7 ∧ Dot r i p := by
  obtain ⟨u,v⟩ := p
  simp [unit] at h
  simp only [Dot]
  omega

theorem spot (r : Int) (i : Nat) : post r i∈unit r i := by
  simp [post,unit]

theorem rack_hit (h : p∈rack r m) : ∃ i, i<m ∧ p∈unit r i := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rcases memJoin.mp h with x|x
    · obtain ⟨i,t,y⟩ := ih x; exact ⟨i,Nat.lt.step t,y⟩
    exact ⟨m,Nat.lt_succ_self _,x⟩

theorem rack_box (h : p∈rack r m) : 2≤p.2 ∧ p.2<slot m-2 := by
  obtain ⟨i,t,h⟩ := rack_hit h
  have a := unit_hit h
  unfold slot at *
  omega

theorem rack_clean (r : Int) (m : Nat) : Distinct (rack r m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine cleanJoin ih (unit_clean _ _) ?_
    intro p a b
    have q := (rack_box a).2
    have k := (unit_hit b).1
    omega

theorem rack_go (r : Int) (m : Nat) : Trail (r,2) (rack r m) (lap r m) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih.join (unit_go r m)

theorem rack_post (r : Int) (lt : i<m) : post r i∈rack r m := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [rack,memJoin]
    by_cases eq : i=m
    · subst i; exact Or.inr (spot _ _)
    exact .inl (ih (by omega))

end MDStair.Snake

