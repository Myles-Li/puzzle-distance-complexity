-- SPDX-License-Identifier: MIT
-- 由下沿、左边、蛇形行带、上沿与右边闭合成一圈，四段直边均不重复拐点。
import SnakeBody
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1300000
variable {p q : Pos} {n N : Nat}

def left (N : Nat) := upLine N 1 (N-1-18*rows N)
def top (N : Nat) := east 1 1 (N-1)
def right (N : Nat) := downLine 1 N (N-1)
def rowsOf (N : Nat) := ladd N (cols N) (rows N)
def body (N : Nat) := left N ++ rowsOf N
def front (n N : Nat) := floor n N ++ body N
def around (n N : Nat) := front n N ++ (top N ++ right N)

theorem left_go (f : Fit n N) : Trail (N,1) (left N) (low (rows N),1) := by
  have h := upLine_go (N:Int) 1 (N-1-18*rows N)
  have b := f.big
  rw [show (N:Int)-↑(N-1-18*rows N)=low (rows N) by unfold low rows; omega] at h
  exact h

theorem left_box (_f : Fit n N) (h : p∈left N) :
    p.2=1 ∧ low (rows N)<p.1 ∧ p.1≤N := by
  have c := upLine_box h
  unfold low rows at *; omega

theorem around_go (f : Fit n N) :
    Trail (corner N) (around n N) (corner N) := by
  have h := f.big
  have eq : (1:Int)+↑(N-1)=N := by omega
  have a := east_go 1 1 (N-1)
  have b := downLine_go 1 N (N-1)
  rw [eq] at a b
  exact ((floor_path f).join ((left_go f).join (ascend f.space.1 _))).join (a.join b)

theorem body_box (f : Fit n N) (s : p∈body N) :
    1<p.1 ∧ p.1≤N ∧ 1≤p.2 ∧ p.2<N ∧ (p.2=1 ∨ p.1≤low (rows N)) := by
  have b := f.space
  have := f.big
  rcases memJoin.mp s with h|h
  · obtain ⟨u,v,w⟩ := left_box f h
    exact ⟨by omega,w,by omega,by omega,.inl u⟩
  obtain ⟨u,v,w,x,_⟩ := frame f.space.1 h
  exact ⟨u,by omega,w,x,.inr v⟩

theorem front_box (f : Fit n N) (s : p∈front n N) :
    1<p.1 ∧ p.1≤N ∧ 1≤p.2 ∧ p.2≤N ∧ (p.2=N → p.1=N) := by
  have := f.big
  rcases memJoin.mp s with h|h
  · have := floor_box f h; omega
  have := body_box f h; omega

theorem lids (f : Fit n N) (s : p∈top N++right N) :
    InBoard N p ∧ (p.1=1 ∨ (p.2=N ∧ p.1<N)) := by
  have := f.big
  unfold InBoard
  rcases memJoin.mp s with m|m
  · have := east_box m; omega
  have := downLine_box m; omega

theorem around_fit (f : Fit n N) (s : p∈around n N) : InBoard N p := by
  rcases memJoin.mp s with h|h
  · have := front_box f h; unfold InBoard; omega
  exact (lids f h).1

theorem around_unique (f : Fit n N) : Distinct (around n N) := by
  have b := f.space
  have d := f.big
  have l : Distinct (body N) := by
    refine cleanJoin (upLine_ok _ _ _) (ladd_ok b.1 _) ?_
    intro p x y
    have j := left_box f x; have u := frame b.1 y; omega
  have p : Distinct (front n N) := by
    refine cleanJoin (floor_ok f) l ?_
    intro z x y
    have i := floor_box f x; have j := body_box f y; omega
  have o : Distinct (top N++right N) := by
    refine cleanJoin (east_ok _ _ _) (downLine_ok _ _ _) ?_
    intro z x y
    have h := east_box x; have k := downLine_box y; omega
  refine cleanJoin p o ?_
  intro z x y
  have h := front_box f x; have k := (lids f y).2; omega

theorem last_form (big : 64≤N) : ∃ v,right N=v++[tail N] := by
  obtain ⟨t,e⟩ : ∃ t,N-1=t+1 := ⟨N-2,by omega⟩
  rw [right,downLine,e,run_last]
  simp only [show (1:Int)+t=N-1 by omega]
  exact ⟨_,rfl⟩

def route (n N : Nat) : List Pos := match around n N with
  | [] => []
  | _::l => l

theorem outline (f : Fit n N) :
    ∃ l, around n N=corner N::head N::(l++[tail N]) := by
  obtain ⟨u,a⟩ := floor_two f
  obtain ⟨v,b⟩ := last_form f.big
  simp only [around,front,a,b,List.cons_append,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem split (f : Fit n N) : around n N=corner N::route n N := by
  obtain ⟨_,e⟩ := outline f
  rw [route,e]

theorem route_shape (f : Fit n N) :
    ∃ l,route n N=head N::(l++[tail N]) := by
  obtain ⟨l,e⟩ := outline f
  rw [route,e]
  exact ⟨l,rfl⟩

theorem route_chain (f : Fit n N) : Chain (corner N) (route n N) (corner N) := by
  have h := around_go f; rw [split f] at h; exact h.2

end MDStair.Snake
#print axioms MDStair.Snake.route_chain

