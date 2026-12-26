-- SPDX-License-Identifier: MIT
import GridListing

/-!
用公式生成一份有限路径表，再在显式计数下转为双端盘。
printBudget 只计算从路径表到盘的步骤，上游线路、查管及制管另计。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost TileNet.Frame StaticPrint
variable {m r : Nat}

namespace Braid
open DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

variable (b : AIG.Frame.Blueprint d is gs z)
    (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def printData : Batch := batch (install b pick one) (Site.home b m)

theorem charged :
    let t := printData b pick one
    t.plates.length ≤ content t.plates ∧ 4*content t.plates ≤ t.n*t.n ∧
    t.print.out = save (emit b pick one) ∧ t.print.cost ≤ printBudget t.n := by
  obtain ⟨small,limit⟩ := batch_size (install b pick one) (Site.at_corner b m)
  exact ⟨small,limit,(Batch.print_eq _).trans (record_eq _ (Site.at_corner b m) rfl),
    Batch.print_bound _ small limit⟩

#print axioms printData
#print axioms charged
end Braid

def compilation (f : Statement m (Fin r)) : Batch :=
  Braid.printData (draw f) (rawPin r) (raw_distinct r)

def guidance (f : Statement m (Fin r)) : Batch :=
  Braid.printData (route (commonForm f)) (rawPin r) (raw_distinct r)

theorem bill (f : Statement m (Fin r)) :
    let t := compilation f
    t.n ≤ degreeFive m r f.size ∧ t.plates.length ≤ content t.plates ∧
      4*content t.plates ≤ t.n*t.n ∧ t.print.out = issue f ∧ t.print.cost ≤ printBudget t.n :=
  ⟨tight_width f, Braid.charged (draw f) (rawPin r) (raw_distinct r)⟩

theorem bill_direction (f : Statement m (Fin r)) :
    let t := guidance f
    t.n ≤ extent (m+1) r (f.size+12) ∧ t.plates.length ≤ content t.plates ∧
      4*content t.plates ≤ t.n*t.n ∧ t.print.out = advice f ∧ t.print.cost ≤ printBudget t.n :=
  ⟨(advised f).1,Braid.charged (route (commonForm f)) (rawPin r) (raw_distinct r)⟩

#print axioms bill
#print axioms bill_direction
end Grid
