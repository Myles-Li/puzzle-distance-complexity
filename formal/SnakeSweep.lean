-- SPDX-License-Identifier: MIT
-- 每两行组成一片。下行向右，上行向左，均从左边界接续。
import SnakeLine
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 970000
variable {p q x : Pos} {r a b : Int} {i j m d N : Nat} {l : List Pos}

theorem flip (h : Adj p q) : Adj q p := by unfold Adj at *; omega
theorem backwards (t : Chain p l q) : Chain q l.reverse p := by
  induction l generalizing p with
  | nil => exact flip t
  | cons v xs ih =>
    rw [List.reverse_cons]
    exact attach (ih t.2) ⟨rfl,flip t.1⟩

theorem in_rev : p∈l.reverse ↔ p∈l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons,memJoin,ih,List.mem_cons]
    simp [or_comm]

theorem clean_rev (ok : Distinct l) : Distinct l.reverse := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons]
    refine cleanJoin (ih ok.2) ⟨by simp,trivial⟩ ?_
    intro y h k
    have eq : y=x := by simpa using k
    subst y; exact ok.1 (in_rev.mp h)

theorem across (r : Int) (width : 9*m+3≤N) :
    Chain (r,1) (bars r N m) (r,(N:Int)-1) :=
  attach (xs:=[]) (q:=(r,2)) (by change Adj _ _; unfold Adj; omega) (bars_go r width)

def goR (r : Int) (N m : Nat) := (r,1)::bars r N m
def goL (r : Int) (N m : Nat) := (r,(N:Int)-1)::(bars r N m).reverse

theorem r_ok (r : Int) (width : 9*m+3≤N) : Distinct (goR r N m) :=
  ⟨fun h => by have b := (bars_box width h).1; dsimp at b; omega,bars_ok _ _ _⟩
theorem l_ok (r : Int) (width : 9*m+3≤N) : Distinct (goL r N m) :=
  ⟨fun h => by have b := (bars_box width (in_rev.mp h)).2.1; exact (Int.lt_irrefl _) b,
    clean_rev (bars_ok _ _ _)⟩

def pair (r : Int) (N m : Nat) :=
  (goR r N m ++ upLine r (N-1:Int) 9) ++
  (goL (r-9) N m ++ upLine (r-9) 1 9)

theorem pair_go (r : Int) (width : 9*m+3≤N) :
    Trail (r,1) (pair r N m) (r-18,1) := by
  have a : Trail (r,1) (goR r N m) (r,(N:Int)-1) := ⟨rfl,across r width⟩
  have b : Trail (r-9,(N:Int)-1) (goL (r-9) N m) (r-9,1) :=
    ⟨rfl,backwards (across _ width)⟩
  have t := (a.join (upLine_go r (N-1:Int) 9)).join
    (b.join (upLine_go (r-9) 1 9))
  change Trail _ _ (r-9-9,1) at t
  rw [show r-9-9=r-18 by omega] at t
  exact t

theorem r_box (width : 9*m+3≤N) (h : p∈goR r N m) :
    1≤p.2 ∧ p.2<(N:Int)-1 ∧ r-1≤p.1 ∧ p.1≤r ∧ (p.2=1 ∨ p∈bars r N m) := by
  rcases List.mem_cons.mp h with e|m
  · subst p; exact ⟨Int.le_refl _,by dsimp; omega,by dsimp; omega,Int.le_refl _,.inl rfl⟩
  obtain ⟨a,b,c,d,_⟩ := bars_box width m
  exact ⟨by omega,b,c,d,.inr m⟩

theorem l_box (width : 9*m+3≤N) (h : p∈goL r N m) :
    1<p.2 ∧ p.2≤(N:Int)-1 ∧ r-1≤p.1 ∧ p.1≤r ∧ (p.2=(N:Int)-1 ∨ p∈bars r N m) := by
  rcases List.mem_cons.mp h with e|l
  · subst p; exact ⟨by dsimp; omega,Int.le_refl _,by dsimp; omega,Int.le_refl _,.inl rfl⟩
  obtain ⟨a,b,c,d,_⟩ := bars_box width (in_rev.mp l)
  exact ⟨by omega,by omega,c,d,.inr (in_rev.mp l)⟩

theorem pair_ok (r : Int) (width : 9*m+3≤N) : Distinct (pair r N m) := by
  refine cleanJoin (cleanJoin (r_ok _ width) (upLine_ok _ _ _) ?_)
    (cleanJoin (l_ok _ width) (upLine_ok _ _ _) ?_) ?_
  · intro p h k
    have := r_box width h; have := upLine_box k; omega
  · intro p h k
    have := l_box width h; have := upLine_box k; omega
  intro p h k
  have a : r-9<p.1 := by
    rcases memJoin.mp h with m|m
    · have := r_box width m; omega
    have := upLine_box m; omega
  rcases memJoin.mp k with m|m
  · have := l_box width m; omega
  have := upLine_box m; omega

theorem pair_box (width : 9*m+3≤N) (h : p∈pair r N m) :
    r-18<p.1 ∧ p.1≤r ∧ 1≤p.2 ∧ p.2<N ∧
    (p.2=1 ∨ p.2=(N:Int)-1 ∨ p∈bars r N m ∨ p∈bars (r-9) N m) := by
  rcases memJoin.mp h with h|h <;> rcases memJoin.mp h with a|a
  · obtain ⟨u,v,w,z,k⟩ := r_box width a
    exact ⟨by omega,z,u,by omega,k.imp_right (fun j => .inr (.inl j))⟩
  · have b := upLine_box a
    exact ⟨by omega,by omega,by omega,by omega,.inr (.inl b.1)⟩
  · obtain ⟨u,v,w,z,k⟩ := l_box width a
    exact ⟨by omega,by omega,by omega,by omega,.inr (k.imp_right Or.inr)⟩
  have b := upLine_box a
  exact ⟨by omega,by omega,by omega,by omega,.inl b.1⟩

end MDStair.Snake
#print axioms MDStair.Snake.pair_ok

