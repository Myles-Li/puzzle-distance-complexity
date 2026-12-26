-- SPDX-License-Identifier: MIT
import EditLoop
import EditPad

/-! 任意三文字子句表的可满足性，等价于两个指定 Loopover 补全的两步可达性。 -/
namespace Grid.Duo.Middle.Edition
open Four (startWord endWord)
open Small (once)
open LoopLock.Quant (Valid)
open LoopLock.Quant.EditPad (pad)
variable {cs : LoopLock.SAT.Raw}

theorem loop_gap (h : LoopLock.SAT.Three cs) :
    let G := loopGraph (pad cs 0 2) 2 1
    let A := loopFace (pad cs 0 2) startWord
    let C := loopFace (pad cs 0 2) endWord
    let Z := ∃ a, Valid cs a
    G.ok A ∧ G.ok C ∧ G.differs A C 6 ∧
    (ShortPair G A C ↔ Z) ∧ (Shortest G A C 2 ↔ Z) ∧ (Shortest G A C 4 ↔ ¬Z) := by
  have three := LoopLock.Quant.EditPad.three h 0 2
  refine local_gap (loopChart 2 once three) (∃ a, Valid cs a) ?_
    (loop_show three startWord) (loop_show three endWord)
  intro u D s m
  rw [loop_test three once s]
  exact ⟨fun t => (LoopLock.Quant.EditPad.ignores cs _).mp (t m),
    fun ok _ => (LoopLock.Quant.EditPad.ignores cs _).mpr ok⟩

#print axioms loop_gap

end Grid.Duo.Middle.Edition
