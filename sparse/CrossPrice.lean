-- 统一估价。实提议的第一个失配层支付基准格间的距离，虚提议另付全盘上界。
import sparse.FoldMetric
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src : Nat → Cell} {basePay : Nat → Nat} {q p : Stub}

open Rated (Mesh cornerAt)

def beacon (post : Bool) (k D b s J : Nat) (seq : Nat → Rated.Mixed.Pin R) (x : Nat) (C : Cell) :=
  Rated.Mixed.base k b s (face D C) (residue (seq (x/2/J)).atPoint (if post then 1-x%2 else x%2) (stripe D C))

def homeAt (k D : Nat) (u : Offers (k*D) Z) (post : Bool) (seq : Nat → Rated.Mixed.Pin R) (b s J x : Nat) :=
  beacon post k D b s J seq (u.group x) (u.spot post x)
noncomputable def landing (post : Bool) (f : Cuts G Z) (k b s J : Nat) (seq : Nat → Rated.Mixed.Pin R) :=
  if post then back f k J b s seq else front f k J b s seq

namespace Atlas
variable (z : Atlas k D R G Z) (u : Offers (k*D) Z) (f : Pieces (k*D) h)
    (post : Bool) (seq : Nat → Rated.Mixed.Pin R)
theorem landed (post : Bool) (b s J : Nat) (seq : Nat → Rated.Mixed.Pin R)
    (iy : y<live k R G) :
    landing post z.f k b s J seq y =
      beacon post k D b s J seq (group z.f k R y) (cubeAt k D R y) := by
  have p := (z.g.stub iy).2.1
  have e := (z.raw y).1
  simp only [beacon,group,if_pos iy,bdiv p,bmod p,date,Ticket.stamp,cubeAt,
    cube_face z.sq e,cube_stripe z.sq e]
  unfold landing;split <;>rfl

theorem inside_landing (post : Bool) (J : Nat) (seq : Nat → Rated.Mixed.Pin R)
    (mesh : Mesh k b R s) (fit : k*b<n) (y : Nat) :
    inside n (landing post z.f k b s J seq y) := by
  have e := z.raw y
  have go (j r : Nat) := mesh.ref e.2 (Rated.Mixed.stamp_lt k (decode k R y).cell (minor_good (seq j) e.1 r))
  have v (j r : Nat) : inside n (Rated.Mixed.base k b s (decode k R y).cell
      (residue (seq j).atPoint r (decode k R y).serial)) :=
    ⟨Nat.lt_trans (go j r).1 fit,Nat.lt_trans (go j r).2 fit⟩
  unfold landing
  split
  · exact v (z.f.part (decode k R y).burst/J) (1-(decode k R y).owner)
  exact v (z.f.part (decode k R y).burst/J) (decode k R y).owner

theorem tax_one (i : Nat) (ih : i≤h)
    (neq : (z.tree u f M post).label i x≠(z.tree u f M post).seat i y) :
    f.allowance (2*s*D) n i ≤ tax (z.grid u f n s M post) x y := by
  let a := z.tree u f M post
  have e := value_below (F:=fun j =>
    f.allowance (2*s*D) n j * if a.label j x=a.seat j y then 0 else 1) i (show i<h+1 by omega)
  dsimp only [a] at e
  rw [if_neg neq,Nat.mul_one] at e
  exact e

theorem price_match (mesh : Mesh k b R s) (size : b≤2*R*s) (align : Aligned f) (J : Nat)
    (real : u.group x<2*Z)
    (ih : i≤h)
    (eq : (z.tree u f M post).label i x=(z.tree u f M post).seat i y)
    (step : i=h ∨ (z.tree u f M post).label (i+1) x≠(z.tree u f M post).seat (i+1) y) :
    dist (homeAt k D u post seq b s J x) (landing post z.f k b s J seq y) ≤
      tax (z.grid u f n s M post) x y := by
  obtain ⟨e,r⟩ := f.equal_info ih (u.home post x) (z.seat_ok y)
    (u.limit x) (z.group_ok y) eq
  have ry := z.real.mp (e ▸ real)
  rw [z.landed post b s J seq ry,homeAt,e]
  have loc := r real
  rcases step with atEnd|next
  · subst i
    rw [f.bottom,f.bottom] at loc
    rw [loc]
    simp only [dist,Nat.sub_self,Nat.zero_add]
    exact Nat.zero_le _
  have lt : i<h := by
    by_cases full : i=h
    · subst i
      rw [f.bottom,f.bottom] at loc
      exact False.elim (next (by dsimp only [tree];rw [e,loc]))
    omega
  have price := z.tax_one u f post (s:=s) (n:=n) _ lt next
  rw [Pieces.allowance,if_neg (by omega : i+1≠0)] at price
  unfold beacon
  exact Nat.le_trans (z.near align mesh size ih loc (seq _) _)
    price

theorem last_hit {L : Nat → Prop} (root : L 0) (h : Nat) :
    ∃ i, i≤h ∧ L i ∧ (i=h ∨ ¬L (i+1)) := by
  induction h with
  | zero => exact ⟨0,Nat.le_refl _,root,Or.inl rfl⟩
  | succ h ih =>
    by_cases yes : L (h+1)
    · exact ⟨_,Nat.le_refl _,yes,Or.inl rfl⟩
    obtain ⟨i,le,ok,stop⟩ := ih
    refine ⟨i,by omega,ok,Or.inr ?_⟩
    rcases stop with eq|done
    · exact eq.symm ▸ yes
    exact done

theorem priced (mesh : Mesh k b R s) (size : b≤2*R*s) (align : Aligned f) (fit : k*b<n) (J : Nat)
    (valid : ∀ x, x<M → inside n (src x))
    (free : ∀ x, x<M → 2*Z≤u.group x → 2*n≤basePay x)
    (placed : ∀ x, x<M → u.group x<2*Z → dist (src x) (homeAt k D u post seq b s J x)≤basePay x) :
    Fits (z.grid u f n s M post) (fun x y => dist (src x) (landing post z.f k b s J seq y))
      basePay (fun _ => 0) := by
  intro x y hx _
  rw [Nat.add_zero]
  have high := dist_cap (valid x hx) (z.inside_landing post J seq mesh fit y)
  by_cases real : u.group x<2*Z
  · by_cases root : (z.tree u f M post).label 0 x=(z.tree u f M post).seat 0 y
    · obtain ⟨i,ih,eq,step⟩ := last_hit (L:=fun i =>
        (z.tree u f M post).label i x=(z.tree u f M post).seat i y) root h
      exact Nat.le_trans (tri _ _ _) (Nat.add_le_add (placed x hx real)
        (z.price_match u f post seq mesh size align J real ih eq step))
    have price : 2*n ≤ tax (z.grid u f n s M post) x y :=
      z.tax_one u f post 0 (Nat.zero_le _) root
    exact Nat.le_trans high (Nat.le_trans price (Nat.le_add_left _ _))
  exact Nat.le_trans high (Nat.le_trans (free _ hx (by omega)) (Nat.le_add_right _ _))

#print axioms priced
end Atlas
end Ticket.Fold




