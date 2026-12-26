-- 十次等分的层次。前八次分大箱，后两次分自由坐标对应的 D×D 方阵。
import sparse.CrossCalc
import sparse.ScalePanels
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated
open Ticket.Scale (Est sum_cap)
open Ticket.Fold.Guide (price weight byLayer realAverage overhead)
variable {n u x i j d t : Nat}

def panels (u : Nat) (p : 0<u) : Pieces (bins u*foldSide u) 10 where
  row := fun i => u^i
  side := fun i => u^(10-i)
  square := by
    intro i hi
    rw [←Nat.pow_add,Nat.add_sub_of_le hi];exact Nat.pow_add u 8 2
  size := by
    intro i _
    exact Nat.pow_pos p
  first := Nat.pow_add u 8 2
  last := by simp
  divide := by
    intro i j ij j8
    exact ⟨u^(j-i),by rw [←Nat.pow_add,show j-i+(10-j)=10-i by omega]⟩

theorem aligned (p : 0<u) : Aligned (panels u p) := by
  intro i _
  change (∃ t,u^(10-i)=u^2*t) ∨ ∃ t,u^2=u^(10-i)*t
  rcases Nat.le_total 2 (10-i) with le|le
  · exact Or.inl ⟨u^(10-i-2),by rw [←Nat.pow_add,Nat.add_sub_of_le le]⟩
  exact Or.inr ⟨u^(2-(10-i)),by rw [←Nat.pow_add,Nat.add_sub_of_le le]⟩

namespace Big
theorem span (e : Big n u) (i : Nat) (ih : i≤10) :
    Amount u n ((panels u e.pos).allowance (2*pitch n u*foldSide u) n i) (21-i) 0 8 := by
  rw [Pieces.allowance]
  split
  · rename_i a;subst i
    exact ((e.number 2).mul e.side).mono (by decide) (by decide) (by decide)
  rename_i ne
  have d := Est.exactPow (height n) (10-(i-1)) e.pos
  have z := (e.number 2).mul (e.charge.mul d)
  exact z.mono (by omega) (by decide) (by decide)

theorem span20 (e : Big n u) (i : Nat) (ih : i≤10) :
    Amount u n ((panels u e.pos).allowance (2*pitch n u*foldSide u) n i) 20 0 8 := by
  by_cases n0 : i=0
  · subst i
    rw [Pieces.allowance,if_pos rfl]
    exact ((e.number 2).mul e.side).mono (by decide) (by decide) (by decide)
  exact (e.span i ih).mono (by omega) (by decide) (by decide)

theorem allspan (e : Big n u) :
    Amount u n (weight (panels u e.pos) n (pitch n u)) 20 0 88 := by
  refine Est.easy _ e.pos (Nat.le_trans (sum_cap 11 (8*u^20) _
    (fun i hi => (e.span20 i (Nat.le_of_lt_succ hi)).simplify)) ?_)
  rw [←Nat.mul_assoc];exact Nat.le_refl _

theorem price_bound (e : Big n u) (i : Nat) (ih : i≤10) :
    Amount u n (price (panels u e.pos) (res u) (stages u) (drift u+walk u*fail u) i) (27+i) 0 6 := by
  have r := Est.exactPow (height n) i e.pos
  have v := Est.exactPow (height n) (10-i) e.pos
  have z := (((e.number 2).mul e.G).mul (r.mul r)).mul (e.tail.mul v)
  exact z.mono (by omega) (by decide) (by decide)

theorem layer_bound (e : Big n u) (i : Nat) (ih : i≤10) :
    Amount u n ((panels u e.pos).allowance (2*pitch n u*foldSide u) n i *
      price (panels u e.pos) (res u) (stages u) (drift u+walk u*fail u) i) 48 0 48 := by
  have z := (e.span i ih).mul (e.price_bound i ih)
  exact z.mono (by omega) (by decide) (by decide)

theorem layers_bound (e : Big n u) :
    Amount u n (byLayer (panels u e.pos) n (pitch n u)
      (price (panels u e.pos) (res u) (stages u) (drift u+walk u*fail u))) 48 0 528 := by
  refine Est.easy _ e.pos (Nat.le_trans (sum_cap 11 (48*u^48) _
    (fun i hi => (e.layer_bound i (Nat.le_of_lt_succ hi)).simplify)) ?_)
  rw [←Nat.mul_assoc];exact Nat.le_refl _

theorem real_bound (e : Big n u) :
    realAverage (panels u e.pos) n (pitch n u) (res u) (stages u)
      (drift u+walk u*fail u) ≤4096*u^48 := by
  have e0 := e.price_bound 0 (by decide)
  have extra := ((e.number 2).mul e0).mul e.allspan
  have cost := (e.layers_bound.add e.layers_bound).add extra
  exact Nat.le_trans cost.simplify (Nat.mul_le_mul_right _ (by decide))

theorem fixed_bound (e : Big n u) :
    Amount u n (fixedCost n (bins u) (bulk n u) (res u) (pitch n u) (packets n u))
      48 0 476 := by
  have basic := e.cards.mul (((e.number 2).mul e.step).add (e.number 8))
  have dummy := ((e.number 2).mul e.side).mul ((e.number 2).mul e.slots)
  exact (basic.add e.hidden).add dummy

theorem other_bound (e : Big n u) :
    Amount u n (overhead (panels u e.pos) n (bulk n u) (res u) (pitch n u) (packets n u))
      48 0 17144 := by
  have dummy := ((e.number 4).mul ((e.number 2).mul e.slots)).mul e.allspan
  exact ((e.number 2).mul e.fixed_bound).add dummy

#print axioms real_bound
#print axioms other_bound
end Big
end Ticket.Fold.Unit

