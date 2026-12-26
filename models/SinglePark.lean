/- SPDX-License-Identifier: MIT
   选择剩余块中的一个。从公共空列离开、绕行单调入位、回到原空格。-/
import LiftTile
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

structure Front (n k q : Int) (s : Board T) (i : T) (p side : Int) : Prop where
  park : 1<p ∧ p<n ∧ p≠q
  distant : 3 ≤ ((s i).1-k).natAbs
  lane : ∀ j, (s j).2≠q
  beside : 1≤side ∧ side≤n ∧ ((s i).2+1=side ∨ side+1=(s i).2)
  avoid : ∀ j, s j≠((s i).1,side)
  depth : ∀ j, (s j).1=k ∨ ((s i).1-k).natAbs ≤ ((s j).1-k).natAbs
  spacing : ∀ j, (s j).1=k → (s j).2+2≤p ∨ p+2≤(s j).2

variable {k q p side u r c : Int} {i : T} [DecidableEq T]

def Outside (n : Int) (s : Board T) (i : T) (x : Pos) :=
  InBoard n x ∧ ∀ j, j≠i → s j≠x

theorem approach (ok : Proper n s (u,q)) (fr : Front n k q s i p side)
    (atI : s i=(r,c)) (above : r<k) (center : k ≤ n) :
    ∃ d : Nat, (d:Int)≤3*n ∧ Path n s (u,q) s (r+1,c) zero zero d := by
  have blank := ok.blank
  have tile := ok.labeled i
  have gap := fr.distant
  rw [atI] at tile gap
  unfold InBoard at blank tile
  dsimp at blank tile gap
  have empty (j) : (s j).1 ≤ r ∨ k ≤ (s j).1 := by
    have d := fr.depth j; rw [atI] at d; dsimp at d; omega
  obtain ⟨x,l,p1⟩ := free_col (n:=n) (s:=s) q u (k-1) (by omega) (by
    intro j h; unfold between at h
    exact ⟨by unfold InBoard; dsimp; omega, fun t eq => fr.lane t (congrArg Prod.snd eq)⟩)
  obtain ⟨y,m,p2⟩ := free_row (n:=n) (s:=s) (k-1) q c (by omega) (by
    intro j h; unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro t e; have := empty t; rw [e] at this; dsimp at this; omega)
  obtain ⟨z,j,p3⟩ := free_col (n:=n) (s:=s) c (k-1) (r+1) (by omega) (by
    intro u h; unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro t e; have := empty t; rw [e] at this; dsimp at this; omega)
  exact ⟨_,by omega,liftClear (free_after (free_after p1 p2) p3)⟩

theorem go_home (ok : Proper n s (u,q)) (fr : Front n k q s i p side)
    (atI : s i=(r,c)) (above : r<k) (center : k ≤ n) :
    ∃ d : Nat, (d:Int)≤2*n ∧ Path n (put s i (k,p)) (k-1,p)
        (put s i (k,p)) (u,q) zero zero d := by
  have blank := ok.blank
  have tile := ok.labeled i
  have gap := fr.distant
  have pk := fr.park
  rw [atI] at tile gap
  unfold InBoard at blank tile
  dsimp at blank tile gap
  obtain ⟨x,l,p1⟩ := free_row (n:=n) (s:=put s i (k,p)) (k-1) p q (by omega) (by
    intro j h; unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro t e
    by_cases ht : t=i
    · subst t; simp at e; omega
    · rw [put_other _ _ ht] at e
      have d := fr.depth t; rw [atI,e] at d; dsimp at d; omega)
  obtain ⟨y,m,p2⟩ := free_col (n:=n) (s:=put s i (k,p)) q (k-1) u (by omega) (by
    intro j h; unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro t e
    by_cases ht : t=i
    · subst t; simp at e; omega
    · rw [put_other _ _ ht] at e
      exact fr.lane t (congrArg Prod.snd e))
  exact ⟨_,by omega,liftClear (free_after p1 p2)⟩

theorem park_right (ok : Proper n s (u,q)) (fr : Front n k q s i p side)
    (atI : s i=(r,c)) (above : r<k) (right : c≤p) (center : k ≤ n) :
    ∃ d : Nat, (d:Int)≤15*n ∧ Path n s (u,q) (put s i (k,p)) (u,q)
        (billOne i (r-k).natAbs) (billOne i (c-p).natAbs) d := by
  obtain ⟨first,le1,p1⟩ := approach ok fr atI above center
  obtain ⟨last,le2,p2⟩ := go_home ok fr atI above center
  have start := preserve p1 ok
  have tile := ok.labeled i
  have gap := fr.distant
  have pk := fr.park
  have beside := fr.beside
  rw [atI] at tile gap beside
  unfold InBoard at tile
  dsimp at tile gap beside
  have empty (x y : Int) (bx : r<x ∧ x<k) (byy : 1≤y ∧ y≤n) :
      Outside n s i (x,y) := by
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro j _ eq
    have d := fr.depth j; rw [atI,eq] at d; dsimp at d; omega
  have strip (x : Int) (lo : r≤x) (hi : x≤k-1) :
      Outside n s i (x,c) ∧ Outside n s i (x,side) := by
    by_cases same : x=r
    · subst x
      refine ⟨⟨by unfold InBoard; dsimp; omega, ?_⟩,⟨by unfold InBoard; dsimp; omega, ?_⟩⟩
      · intro j ne e; exact ne (ok.unique _ _ (e.trans atI.symm))
      · intro j _; have := fr.avoid j; rwa [atI] at this
    · exact ⟨empty _ _ (by omega) (by omega),empty _ _ (by omega) (by omega)⟩
  have gar (j : Int) (bj : p-1≤j ∧ j≤p+1) : Outside n s i (k,j) := by
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro l _ h
    have d := fr.spacing l (congrArg Prod.fst h)
    rw [h] at d; dsimp at d; omega
  let d := (k-r-2).toNat
  let t := (p-c).toNat
  have ed := Int.toNat_of_nonneg (a:=k-r-2) (by omega)
  have et := Int.toNat_of_nonneg (a:=p-c) (by omega)
  have de : k-1 = r+d+1 := by dsimp [d]; omega
  have te : p=c+t := by dsimp [t]; omega
  obtain ⟨m,le,path⟩ := PatternSearch.local_parking (f:=Outside n s i)
    (a:=r) (c:=c) (c':=side) (r:=k-1) (p:=p) (d:=d) (t:=t) beside.2.2 de te
    strip (by
      intro j hj hj'
      exact ⟨empty _ _ (by omega) (by omega),empty _ _ (by omega) (by omega)⟩)
    (by simp only [Int.sub_add_cancel]; exact ⟨gar _ (by omega),gar _ (by omega),gar _ (by omega)⟩)
  rw [show k-1+1=k by omega] at path
  have mid := single_lift path atI start (fun _ hx => hx) (by dsimp; omega)
  exact ⟨_,by omega,before p1 (after mid p2)⟩

#print axioms park_right
end Parking
