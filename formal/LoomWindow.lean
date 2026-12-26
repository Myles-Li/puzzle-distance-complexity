-- SPDX-License-Identifier: MIT
import LoomPair
open Belt
namespace Loom
variable {a L R c x y : Int} {r t : Nat}

structure Scale (L R : Int) (r : Nat) : Prop where
  large : 0<r
  wide : L+512*(r:Int)≤R

def Active (L : Int) (r t : Nat) (c : Int) :=
  L+170*(r:Int)≤c ∧ c≤L+205*(r:Int) ∧
  L+180*(r:Int)≤c+1+2*(t:Int) ∧ c+2+2*(t:Int)≤L+250*(r:Int)

theorem cut_active (p : Pick r) (h : t<31*r) (L : Int) :
    Active L r t (cut L p t) ∨ cut L p t=L+300*(r:Int) := by
  unfold cut
  dsimp only
  unfold Active center
  split
  · have := p.room t (by omega)
    omega
  split
  · omega
  split
  · omega
  split
  · have := p.room (t-30*r) (by omega)
    omega
  exact Or.inr rfl

theorem Scale.fits (s : Scale L R r) (p : Pick r) (h : t<31*r) :
    Room (L+2*t) (R-2*t) (cut L p t) := by
  have := s.wide
  have m := cut_active p h L
  unfold Active at m
  constructor <;> omega

theorem Scale.early (s : Scale L R r) (p : Pick r) (h : t<r) :
    L+2*(t:Int)+(r:Int)≤cut L p t := by
  have := s.large
  have m := cut_active p (t:=t) (by omega) L
  unfold Active at m
  omega

theorem cut_same (p q : Pick r) (h : t<31*r) (L : Int) :
    cut L p t=cut L q t ∨ (Active L r t (cut L p t) ∧ Active L r t (cut L q t)) := by
  have a := cut_active p h L
  have b := cut_active q h L
  by_cases e : cut L p t=cut L q t
  · exact .inl e
  right
  unfold cut at *
  dsimp only at *
  unfold Active center at *
  split at e
  · rename_i f
    have := p.room t f
    have := q.room t f
    simp only [if_pos f] at *
    omega
  split at e
  · contradiction
  split at e
  · contradiction
  split at e
  · rename_i g
    have k : t-30*r<r := by omega
    have := p.room _ k
    have := q.room _ k
    simp only [if_neg (show ¬t<r by omega), if_neg (show ¬(7*r≤t ∧ t<15*r ∧ (t-7*r)%2=0) by omega),
      if_neg (show ¬(17*r≤t ∧ t<25*r ∧ (t-17*r)%2=0) by omega),if_pos g]
    omega
  contradiction

theorem step_c (h : Room (L+2*t) (R-2*t) c) (a y : Int) :
    step a L R t c (a-1,y)=Gate a c t (a-1,y) := by
  have n : a-1≠a := by omega
  simp only [step,shift,n,↓reduceIte,pair_c h]
  simp only [Gate,Prod.mk.injEq,n,true_and,false_and,↓reduceIte]
  all_goals repeat first | rfl | (apply Prod.ext <;> simp only <;> omega) | omega | split

theorem step_a (h : Room (L+2*t) (R-2*t) c) (a y : Int)
    (b : L+4*(t:Int)+5≤y) (d : y≤R) :
    step a L R t c (a,y)=Gate a c t (a,y) := by
  have n : a≠a-1 := by omega
  simp only [step,shift,↓reduceIte,pair_a h]
  simp only [Gate,Prod.mk.injEq,n,true_and,false_and,↓reduceIte]
  rw [if_neg (show y+ -(2*(t:Int)) ≠ L+2*t+2 by omega),
      if_neg (show y+ -(2*(t:Int)) ≠ L+2*t+4 by omega),
      if_pos (show L+2*t+1<y+ -(2*(t:Int)) ∧ y+ -(2*(t:Int))≤R-2*t by omega)]
  repeat first | rfl | (apply Prod.ext <;> simp only <;> omega) | omega | split

theorem Scale.on (s : Scale L R r) (a : Int) (p : Pick r) (h : t<31*r)
    (v : XY) (m : Inside a L r v) :
    step a L R t (cut L p t) v=Gate a (cut L p t) t v := by
  obtain ⟨x,y⟩ := v
  rcases m with ⟨e|e,l,b⟩
  · change x=a at e
    subst x
    have := s.wide
    apply step_a (s.fits p h) <;> simp only at l b <;> omega
  change x=a-1 at e
  subst x
  exact step_c (s.fits p h) _ _

theorem gate_preserves (q : Active L r t c ∨ c=L+300*(r:Int)) (hr : 0<r)
    (a : Int) (v : XY) (e : ¬Inside a L r v) :
    ¬Inside a L r (Gate a c t v) ∧
    (Active L r t c → Gate a c t v = v) := by
  rcases v with ⟨x,y⟩
  unfold Active at *
  simp only [Gate,Prod.mk.injEq]
  simp only [Inside] at *
  repeat first | exact ⟨e,fun _ => rfl⟩ | omega | split

theorem step_border {c' : Int} (s : Scale L R r) (h : t<31*r)
    (hc : Room (L+2*t) (R-2*t) c) (hc' : Room (L+2*t) (R-2*t) c')
    (a y : Int) (k : y<L+4*(t:Int)+5 ∨ R<y) :
    ¬Inside a L r (step a L R t c (a,y)) ∧
    step a L R t c (a,y) = step a L R t c' (a,y) := by
  have := s.wide
  have skip (v : Int) (m : Room (L+2*t) (R-2*t) v) :
      y+ -(2*(t:Int)) ≠ v+1 ∧ y+ -(2*(t:Int)) ≠ v+2 := by cases m; omega
  obtain ⟨b,d⟩ := skip c hc
  obtain ⟨b',d'⟩ := skip c' hc'
  simp only [step,shift,↓reduceIte,pair_a hc,pair_a hc',b,d,b',d',and_true]
  simp only [Inside]
  repeat first | omega | split

theorem step_b {c' : Int} (s : Scale L R r) (h : t<31*r)
    (hc : Room (L+2*t) (R-2*t) c) (hc' : Room (L+2*t) (R-2*t) c')
    (a y : Int) :
    ¬Inside a L r (step a L R t c (a+1,y)) ∧
    step a L R t c (a+1,y) = step a L R t c' (a+1,y) := by
  have := s.wide
  have n : a+1 ≠ a := by omega
  simp only [step,shift,n,↓reduceIte,pair_b hc,pair_b hc',and_true]
  simp only [Inside]
  repeat first | omega | split

theorem gate_match (a : Int) (p q : Pick r) (h : t<31*r) (v : XY)
    (e : ¬ Inside a L r v) :
    ¬Inside a L r (Gate a (cut L p t) t v) ∧
    Gate a (cut L p t) t v=Gate a (cut L q t) t v := by
  have one := gate_preserves (cut_active p h L) (by omega) a v e
  refine ⟨one.1,?_⟩
  rcases cut_same p q h L with eq|⟨f,g⟩
  · rw [eq]
  exact (one.2 f).trans ((gate_preserves (cut_active q h L) (by omega) a v e).2 g).symm

