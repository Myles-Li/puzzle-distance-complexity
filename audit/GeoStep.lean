-- SPDX-License-Identifier: MIT
-- 一个合法邻步只移动目的格上的唯一标签，故费用和恰为一。
import GeoSegment
set_option maxHeartbeats 900000
open ClearRows Parking OptimalSearch
namespace Geo
variable {n : Nat} {a b : XY} {r x y t : Int}

theorem sound_step (hb : InBoard n b) (h : Adj a b) : Sound n a b (line a b) := by
  intro T l clean all s ok start
  have next := ok.take hb (by rw [start]; exact h)
  obtain ⟨i,hit⟩ := next.1.2.2.2.2
  change s.1 i=b at hit
  let f := fun j => (line a b (s.1 j)).cost
  have charged : f i=1 := by
    simp [f,line_adj h,hit]
  have zero : ∀ j, j≠i → f j=0 := by
    intro j ne
    have off : s.1 j≠b := fun t => ne (ok.1.unique j i (t.trans hit.symm))
    simp [f,line_adj h,off]
  have pay := Belt.transfer f (fun _ => 0) l clean i (all i) zero
  rw [charged,total_zero,Nat.add_zero] at pay
  refine ⟨Belt.next s b,next.2,rfl,?_,?_⟩
  · intro j
    simp only [Belt.next,scatter,start,line_adj h]
    split <;> rfl
  change Walk (RealEdge n) s (total (l.map f)) _
  rw [pay]
  exact .snoc .root next.1

end Geo
#print axioms Geo.sound_step
