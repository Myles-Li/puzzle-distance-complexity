-- SPDX-License-Identifier: MIT
import GridMiddleNear

/-!
直接调用实际制板器，不添加付费位。每个可见字都能逐格印出，
其最短解的两种可能费用完全由原公式是否能在中心延拓决定。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat}

def machine (f : Statement q (Fin r)) (hd : 1≤d) := Grid.direct (formula f hd)

def offer (f : Statement q (Fin r)) (hd : 1≤d) := save (machine f hd)

def plate (f : Statement q (Fin r)) (hd : 1≤d) (w : Code q d) : Board (offer f hd).n :=
  (machine f hd).board w

def high (f : Statement q (Fin r)) (hd : 1≤d) (A : Board (offer f hd).n) :=
  (offer f hd).fill A ∧ Exact (offer f hd).rule A ((offer f hd).K+2)

theorem made (f : Statement q (Fin r)) (hd : 1≤d) :
    Oriented (machine f hd) (Directed (formula f hd)) Prod.fst :=
  (direct_ok _).2

theorem output (f : Statement q (Fin r)) (hd : 1≤d) :
    let o := offer f hd
    o.n≤degreeFive (width q d) r (f.size+4*width q d+10) ∧ o.Legal (width q d) ∧
    Cube (plate f hd) o.fill := by
  refine ⟨Census.direct_bounded _ r _ (Nat.le_refl _) (Nat.le_of_eq (formula_size f hd)),
    (made f hd).complete.saved,?_⟩
  have c := (made f hd).complete.cube
  have e : (offer f hd).fill=boards (machine f hd) := fill_eq _
  rw [e]
  exact c

theorem endpoints (f : Statement q (Fin r)) (hd : 1≤d) :
    (offer f hd).left=plate f hd (zeros _) ∧
    (offer f hd).right=plate f hd (ones _) := ⟨left_eq _,right_eq _⟩

theorem printed (f : Statement q (Fin r)) (hd : 1≤d) (a b : Code q d) :
    Number (fun i => plate f hd a i≠plate f hd b i) (3*distance a b) :=
  changed (machine f hd).gates a b

theorem price (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (w : Code q d) :
    let o := offer f hd
    (Exact o.rule (plate f hd w) o.K ↔ ¬Failed f hd w) ∧
    (Exact o.rule (plate f hd w) (o.K+2) ↔ Failed f hd w) := by
  let o := offer f hd
  have rate (j : Nat) : Exact o.rule (plate f hd w) (o.K+2*j) ↔
      Nearest (Directed (formula f hd)) w j :=
    ((made f hd).complete.standard (made f hd).valid).exact (feasible f hq hd) w j
  by_cases e : Failed f hd w
  · have two : Exact o.rule (plate f hd w) (o.K+2) := (rate 1).mpr (nearby f hq hd e)
    refine ⟨⟨fun a => ?_,fun g => (g e).elim⟩,iff_of_true two e⟩
    have diff : o.K=o.K+2 := a.unique two
    omega
  have base : Exact o.rule (plate f hd w) o.K := (rate 0).mpr (best_here f hd e)
  refine ⟨iff_of_true base e,⟨fun a => ?_,fun g => (e g).elim⟩⟩
  have diff : o.K=o.K+2 := base.unique a
  omega

theorem all_prices (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    let o := offer f hd
    ∀ A, o.fill A → Exact o.rule A o.K ∨ Exact o.rule A (o.K+2) := by
  intro o A a
  obtain ⟨w,rfl⟩ := (output f hd).2.2.onto A a
  by_cases e : Failed f hd w
  · exact .inr ((price f hq hd w).2.mpr e)
  exact .inl ((price f hq hd w).1.mpr e)

theorem expensive (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (w : Code q d) :
    high f hd (plate f hd w) ↔ Failed f hd w :=
  ⟨fun e => (price f hq hd w).2.mp e.2,
    fun fail => ⟨(output f hd).2.2.ok w,(price f hq hd w).2.mpr fail⟩⟩

#print axioms output
#print axioms printed
#print axioms price
#print axioms all_prices
#print axioms expensive

end Grid.Duo.Middle
