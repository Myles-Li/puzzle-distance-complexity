-- SPDX-License-Identifier: MIT
-- 对按给定交换表生成的 Blueprint，利用安装数和交换列数得到四次盘边界。
import TileRecord
namespace TileNet.Frame.Site
open AIG DirectedTRVB
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {ii : Enum I} {gg : Enum G} {z : I}
    (b : AIG.Frame.Blueprint d ii gg z)

def Budget :=
  let c := (AIG.Frame.grid d ii gg z).length
  b.q.plan.ties+b.q.plan.columns≤ports ii gg+5*c

theorem by_counts
    (ties : b.q.plan.ties=ports ii gg+4*(AIG.Frame.grid d ii gg z).length)
    (cols : b.q.plan.columns=(AIG.Frame.grid d ii gg z).length) : Budget b := by
  unfold Budget
  rw [ties,cols]
  omega

def quartic (ii : Enum I) (gg : Enum G) (m : Nat) :=
  16000000*((m+1)*wireBound ii gg*(2*outerBound ii gg+1))

theorem compact (h : Budget b) (m : Nat) : width b m≤quartic ii gg m := by
  have line := (braid_length d ii gg z).1
  have eq := closedEq b.q
  have legs : 4*(closedData b.q).seq.length+2 ≤ 4*wireBound ii gg := by
    unfold Budget at h
    unfold wireBound
    omega
  have size : wide d ii gg z+1≤2*outerBound ii gg+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (fits d ii gg z)) _
  refine Nat.le_trans (closedSpan_le b.q m _) (Nat.le_trans
    (Nat.mul_le_mul_left 4000000 (Nat.mul_le_mul (Nat.mul_le_mul_left _ legs) size)) ?_)
  rw [← Nat.mul_assoc (m+1) 4,Nat.mul_comm (m+1) 4,Nat.mul_assoc 4,
    Nat.mul_assoc 4,← Nat.mul_assoc 4000000 4]
  exact Nat.le_refl _

variable {is : Enum (Option I)} {gs : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) is gs none) (l : Layers d)

theorem compact_record (cost : Budget g) :
    let r := deliver g l
    r.n≤quartic is gs 0 ∧ r.restore.Valid (∃ x, eval l x=true) ∧
    r.cells.length=r.n*r.n ∧ r.pairs≤1+4*(r.n*r.n) ∧
    r.replay.1=true ∧ r.replay.2≤Record.limit r.n :=
  ⟨compact g cost 0,(delivered g l).2⟩

#print axioms by_counts
#print axioms compact
#print axioms compact_record
end TileNet.Frame.Site
