-- SPDX-License-Identifier: MIT
import LoomWindow
import LoomMatch

namespace Loom
variable {a L R : Int} {r t : Nat}

theorem Scale.law (s : Scale L R r) (a : Int) :
    Law a L r (step a L R) := by
  refine ⟨fun p _ h => s.on a p h,?_⟩
  rintro p q t h ⟨x,y⟩ m
  have hp := s.fits p h
  have hq := s.fits q h
  by_cases v : x=a-1
  · subst x
    rw [step_c hp,step_c hq]
    exact gate_match a p q h _ m
  by_cases u : x=a
  · subst x
    by_cases l : L+4*(t:Int)+5≤y ∧ y≤R
    · rw [step_a hp a y l.1 l.2,step_a hq a y l.1 l.2]
      exact gate_match a p q h _ m
    exact step_border s h hp hq _ _ (by omega)
  by_cases b : x=a+1
  · subst x
    exact step_b s h hp hq _ _
  simpa only [step,shift,u,↓reduceIte,pair_other u v b, and_true] using m

theorem play_inside (s : Scale L R r) (p : Pick r) (h : t≤31*r) {v : XY}
    (z : Inside a L r v) : Inside a L r (play L (step a L R) p t v) := by
  induction t with
  | zero => exact z
  | succ t ih =>
    have k := ih (by omega)
    rw [play,(s.law a).on _ _ h _ k]
    have g := cut_active p (t:=t) h L
    unfold Active at g
    unfold Gate
    dsimp only
    generalize play L (step a L R) p t v = w at *
    rcases w with ⟨x,y⟩
    simp only [Inside,Prod.mk.injEq] at *
    repeat first | exact k | omega | split

def sim (a L R : Int) (p : Pick r) (t : Nat) (v : XY) :=
  shift a (-(2*(t:Int))) (play L (step a L R) p t v)

theorem sim_zero (a L R : Int) (p : Pick r) (v : XY) :
    sim a L R p 0 v = v := by
  rcases v with ⟨x,y⟩
  by_cases h : x=a <;> simp [sim,play,shift,h]

theorem sim_next (a L R : Int) (p : Pick r) (t : Nat) (v : XY) :
    sim a L R p (t+1) v =
      pair a (L+2*t) (R-2*t) (cut L p t) (sim a L R p t v) := by
  simp only [sim,play,step,Int.ofNat_succ,shift_cancel]

theorem sim_close (s : Scale L R r) (a : Int) (p q : Pick r) :
    sim a L R p (31*r)=sim a L R q (31*r) := by
  funext v
  unfold sim
  rw [close s.large (s.law a) p q v]

theorem sim_inside (s : Scale L R r) (p : Pick r) (h : t≤31*r)
    {v : XY} (z : Inside a L r v) :
    a-1 ≤ (sim a L R p t v).1 ∧ (sim a L R p t v).1 ≤ a ∧
    L+90*r ≤ (sim a L R p t v).2 := by
  have g := play_inside s p h z
  unfold sim shift
  unfold Inside at g
  split <;> omega

theorem sim_inj (s : Scale L R r) (a : Int) (p q : Pick r)
    (e : ∀ v, Inside a L r v → sim a L R p r v=sim a L R q r v) :
    ∀ i, i<r → p.f i=q.f i := by
  apply encode s.large (s.law a) p q
  intro v z
  have u := congrArg (shift a (2*r)) (e v z)
  simp only [sim,shift_inv] at u
  exact u

#print axioms sim_inj
#print axioms sim_close
end Loom

