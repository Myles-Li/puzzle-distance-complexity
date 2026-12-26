-- SPDX-License-Identifier: MIT
-- 合取型判定的实际程序。输入仅两棵公式，输出完整标准盘和具体解列表。
import TileReview
namespace TileNet.Double
open Physical TileCharge PuzzleLogic TileNet.Frame TileNet.Formula
variable {I : Type} [DecidableEq I] (f g : Form I)

def puzzle : Record := Site.inspect (draw (selector f g)) (chip (selector f g)).schedule (pin f g)

theorem review :
    Review (puzzle f g).restore (∃ x, sat f x) (∃ x, sat g x) := by
  have yes : Possible (chip (selector f g)).schedule (pin f g) true ↔ ∃ x, sat f x :=
    selector_ok f g true
  have no : Possible (chip (selector f g)).schedule (pin f g) false ↔ ∃ x, sat g x :=
    selector_ok f g false
  rw [← propext yes,← propext no]
  exact Site.inspected (draw (selector f g)) (chip (selector f g)).schedule _

theorem price (q : Form I) : Site.width (draw q) 1≤2*fourth q.size := by
  have h := Site.compact (draw q) (counts q) 1
  refine Nat.le_trans h (Nat.le_trans ?_ (Nat.mul_le_mul_left 2 (fourth_size q)))
  simp only [Site.quartic,Nat.zero_add,Nat.one_mul]
  rw [Nat.mul_assoc 2, Nat.mul_left_comm 2 16000000]
  exact Nat.le_refl _

theorem size :
    let v := puzzle f g
    v.n≤2*fourth (f.size+g.size+5) ∧ v.cells.length=v.n*v.n ∧
    v.pairs≤1+4*(v.n*v.n) ∧ v.replay.1=true ∧ v.replay.2≤Record.limit v.n := by
  have lim := price (selector f g)
  rw [selector_size] at lim
  exact ⟨lim,Site.inspect_size (draw (selector f g)) (chip (selector f g)).schedule _⟩

theorem decision :
    let r := (puzzle f g).restore
    r.Valid (∃ x, sat g x) ∧
      (Locked r.blank r.board r.path ↔ (∃ x, sat f x) ∧ ¬∃ x, sat g x) ∧
      ((Optimal (ordinary r.blank) r.board r.path ∧ Tie.Disconnected r.blank r.board)
        ↔ (∃ x, sat f x) ∧ ¬∃ x, sat g x) :=
  ⟨(review f g).valid,(review f g).locked,(review f g).network⟩

#print axioms puzzle
#print axioms review
#print axioms size
#print axioms decision
end TileNet.Double




