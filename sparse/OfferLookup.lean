-- 单射槽清单的全域反查。非槽位置统一以清单长度为哨兵。
import sparse.RegionFinal
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated
open SharedLine (total total_change total_mono total_add total_const)
variable {n N i j M : Nat} {p : Cell}

structure Table (n N : Nat) where
  locate : Nat → Cell
  ok : ExactShift.Good n N locate
  clear : ∀ i, i<N → locate i≠corner n

namespace Table
variable (t : Table n N)

noncomputable def find (p : Cell) : Nat := by
  let _ := Classical.propDecidable (Covers N t.locate p)
  exact if h : Covers N t.locate p then h.choose else N

theorem found (h : Covers N t.locate p) : t.find p<N ∧ t.locate (t.find p)=p := by
  rw [find,dif_pos h]
  exact h.choose_spec

theorem home (h : i<N) : t.find (t.locate i)=i := by
  obtain ⟨lo,eq⟩ := t.found ⟨i,h,rfl⟩
  exact t.ok.inj _ _ lo h eq

theorem inverse (h : t.find p<N) : t.locate (t.find p)=p := by
  by_cases yes : Covers N t.locate p
  · exact (t.found yes).2
  rw [find,dif_neg yes] at h
  exact False.elim ((Nat.lt_irrefl N) h)

theorem cornered : t.find (corner n)=N := by
  have no : ¬Covers N t.locate (corner n) := by
    rintro ⟨i,hi,e⟩
    exact t.clear i hi e
  rw [find,dif_neg no]

#print axioms inverse
end Table
end Ticket
