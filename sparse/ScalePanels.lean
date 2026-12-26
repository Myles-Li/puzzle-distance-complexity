-- 八层细分。每次把当前区域分成 u×u 个等大区域，只对实键的超额放大 u²。
import sparse.ScaleRoute
import sparse.TypicalResult
namespace Ticket.Scale
open SlideCore SharedGrid Freight SharedLine Rated RatedLine
open Guide (price weight byLayer realAverage overhead)
variable {n u x i j d t : Nat}

def panels (u : Nat) (p : 0<u) : Pieces (bins u) 8 where
  row := fun i => u^i
  side := fun i => u^(8-i)
  square := by
    intro i hi
    rw [←Nat.pow_add,Nat.add_sub_of_le hi];rfl
  size := by
    intro i _
    exact Nat.pow_pos p
  first := rfl
  last := by simp
  divide := by
    intro i j ij j8
    exact ⟨u^(j-i),by rw [←Nat.pow_add,show j-i+(8-j)=8-i by omega]⟩

theorem sum_cap (d t : Nat) (F : Nat → Nat) (e : ∀ i, i<d → F i≤t) :
    total d F ≤ d*t := by rw [←total_const d t];exact total_mono _ e

namespace Big
theorem span (e : Big n u) (i : Nat) (ih : i≤8) :
    Amount u n ((panels u e.pos).allowance (bulk n u) n i) (18-i) 0 4 := by
  rw [Pieces.allowance]
  split
  · rename_i a;subst i
    exact ((e.number 2).mul e.side).mono (by decide) (by decide) (by decide)
  rename_i ne
  have d := Est.exactPow (height n) (8-(i-1)) e.pos
  have z := (e.number 2).mul (e.wideB.mul d)
  exact z.mono (by omega) (by decide) (by decide)

theorem span17 (e : Big n u) (i : Nat) (ih : i≤8) :
    Amount u n ((panels u e.pos).allowance (bulk n u) n i) 17 0 4 := by
  by_cases n0 : i=0
  · subst i
    rw [Pieces.allowance,if_pos rfl]
    exact (e.number 2).mul e.side
  exact (e.span i ih).mono (by omega) (by decide) (by decide)

theorem allspan (e : Big n u) :
    Amount u n (weight (panels u e.pos) n (bulk n u)) 17 0 36 := by
  refine Est.easy _ e.pos (Nat.le_trans (sum_cap 9 (4*u^17) _
    (fun i hi => (e.span17 i (Nat.le_of_lt_succ hi)).simplify)) ?_)
  rw [←Nat.mul_assoc];exact Nat.le_refl _

theorem price_bound (e : Big n u) (i : Nat) (ih : i≤8) :
    Amount u n (price (panels u e.pos) u (stages u) (ceilRoot u) i) (22+i) 0 4 := by
  have r := Est.exactPow (height n) i e.pos
  have v := Est.exactPow (height n) (8-i) e.pos
  have z := (((e.number 2).mul e.G).mul (r.mul r)).mul (((e.number 2).mul e.J).mul v)
  exact z.mono (by omega) (by decide) (by decide)

theorem layer_bound (e : Big n u) (i : Nat) (ih : i≤8) :
    Amount u n ((panels u e.pos).allowance (bulk n u) n i *
      price (panels u e.pos) u (stages u) (ceilRoot u) i) 40 0 16 := by
  have z := (e.span i ih).mul (e.price_bound i ih)
  exact z.mono (by omega) (by decide) (by decide)

theorem layers_bound (e : Big n u) :
    Amount u n (byLayer (panels u e.pos) n (bulk n u) (price (panels u e.pos) u (stages u) (ceilRoot u)))
      40 0 144 := by
  refine Est.easy _ e.pos (Nat.le_trans (sum_cap 9 (16*u^40) _
    (fun i hi => (e.layer_bound i (Nat.le_of_lt_succ hi)).simplify)) ?_)
  rw [←Nat.mul_assoc];exact Nat.le_refl _

theorem real_bound (e : Big n u) :
    (u*u)*realAverage (panels u e.pos) n (bulk n u) u (stages u) (ceilRoot u) ≤576*u^42 := by
  have e0 := e.price_bound 0 (by decide)
  have extra := ((e.number 2).mul e0).mul e.allspan
  have cost := (e.layers_bound.add e.layers_bound).add extra
  have r := Est.exactPow (height n) 2 e.pos
  rw [←Nat.pow_two u]
  exact (r.mul cost).simplify

theorem fixed_bound (e : Big n u) :
    Amount u n (fixedCost n (bins u) (bulk n u) u (pitch n u) (stages u) (packets n u))
      42 0 444 := by
  have basic := e.cards.mul (((e.number 2).mul e.step).add (e.number 8))
  have dummy := ((e.number 2).mul e.side).mul ((e.number 2).mul e.slots)
  exact (basic.add e.hidden).add dummy

theorem other_bound (e : Big n u) :
    Amount u n (overhead (panels u e.pos) n (bulk n u) u (pitch n u) (stages u) (packets n u))
      42 0 7512 := by
  have dummy := ((e.number 4).mul ((e.number 2).mul e.slots)).mul e.allspan
  exact ((e.number 2).mul e.fixed_bound).add dummy

#print axioms real_bound
#print axioms other_bound
end Big
end Ticket.Scale
