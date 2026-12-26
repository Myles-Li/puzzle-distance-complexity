-- SPDX-License-Identifier: MIT
-- 三个时刻的逆序不等式。两端同序、中段反序的一对标签，给粗三角不等式留下两单位余量。
import PayerHidden
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {T : Type} {f g h : T → Int} {A B : T → Bool} {x y : T} {l : List T}

def penalty (A B : T → Bool) (x y : T) :=
  if A x && B y || B x && A y then 2 else 0

def Switch (f g h : T → Int) (A B : T → Bool) :=
  ∀ x y, A x=true → B y=true →
    (f x<f y ∧ g y<g x ∧ h x<h y) ∨ (f y<f x ∧ g x<g y ∧ h y<h x)

theorem Switch.flip (s : Switch f g h A B) : Switch f g h B A :=
  fun x y l r => (s y x r l).symm

theorem ordinary (inj : ∀ x y,g x=g y → x=y) (f h : T → Int) (x y : T) :
    pairFee f h x y ≤ pairFee f g x y + pairFee g h x y := by
  by_cases mid : g x=g y
  · have eq := inj x y mid
    simp [eq,pairFee,disagree,Int.lt_irrefl]
  unfold pairFee disagree
  split <;> split <;> split <;> omega

theorem charged_pair (order : (f x<f y ∧ g y<g x ∧ h x<h y) ∨
    (f y<f x ∧ g x<g y ∧ h y<h x)) :
    pairFee f h x y+2≤pairFee f g x y+pairFee g h x y := by
  unfold pairFee disagree
  split <;> split <;> split <;> omega

theorem penalty_pair (inj : ∀ x y,g x=g y → x=y) (s : Switch f g h A B) (x y : T) :
    pairFee f h x y+penalty A B x y≤pairFee f g x y+pairFee g h x y := by
  simp only [penalty,Bool.or_eq_true,Bool.and_eq_true]
  split
  · next m =>
    rcases m with ⟨l,r⟩|⟨l,r⟩
    · exact charged_pair (s x y l r)
    exact charged_pair (s.flip x y l r)
  exact ordinary inj _ _ _ _

def toll (A B : T → Bool) (x : T) (l : List T) :=
  (if A x then 2*(l.filter B).length else 0) + (if B x then 2*(l.filter A).length else 0)

theorem separate (s : Switch f g h A B) (x : T) (a : A x=true) (b : B x=true) : False := by
  have := s x x a b
  omega

theorem toll_cons (s : Switch f g h A B) (x y : T) (l : List T) :
    toll A B x (y::l)=penalty A B x y+toll A B x l := by
  have dis := separate s x
  cases a : A x <;> cases b : B x <;> cases c : A y <;> cases d : B y <;>
    simp [toll,penalty,List.filter_cons,a,b,c,d] at dis ⊢ <;> omega

theorem toll_total (s : Switch f g h A B) (x : T) (l : List T) :
    2*((x::l).filter A).length*((x::l).filter B).length=
      toll A B x l+2*(l.filter A).length*(l.filter B).length := by
  have dis := separate s x
  cases a : A x <;> cases b : B x <;>
    simp [toll,List.filter_cons,a,b,Nat.mul_succ,Nat.add_mul] at dis ⊢ <;> omega

theorem toll_row (inj : ∀ x y,g x=g y → x=y) (s : Switch f g h A B) (x : T) (l : List T) :
    rowFee f h x l+toll A B x l≤rowFee f g x l+rowFee g h x l := by
  induction l with
  | nil => simp [rowFee,toll]
  | cons y l ih =>
    rw [rowFee,toll_cons s,rowFee,rowFee]
    have p := penalty_pair (g:=g) inj s x y
    omega

theorem switch_triangle (inj : ∀ x y,g x=g y → x=y) (s : Switch f g h A B) (l : List T) :
    inv f h l+2*(l.filter A).length*(l.filter B).length≤inv f g l+inv g h l := by
  induction l with
  | nil => simp [inv]
  | cons x l ih =>
    rw [inv,toll_total s,inv,inv]
    have p := toll_row (g:=g) inj s x l
    omega

#print axioms penalty_pair
#print axioms toll_row
#print axioms switch_triangle

-- MARKER
end Geo.Axis
