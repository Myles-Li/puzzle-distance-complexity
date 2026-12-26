-- SPDX-License-Identifier: MIT
-- 负文字根下的布线数量与盘边长。该数字界保留片阵边长 s 作为显式参数。
import TileFrame
namespace TileNet.Frame
open AIG DirectedTRVB
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I}

def vertices (p : AIG.Frame.Program d is gs z f φ) :=
  52 + 8 * is.seq.length + 98 * gs.seq.length + 4*(p.ties + p.columns)

theorem root_length (p : AIG.Frame.Program d is gs z f φ) :
    (AIG.Frame.data p).seq.length + 1 = vertices p := by
  have fsz := AIG.sizes is gs
  have plan := p.size (Bosboom.vertices (AIG.Frame.inputs is gs z) (constraints is gs))
  dsimp only [AIG.Frame.data,Bosboom.labels,vertices]
  rw [len_remove,plan,Bosboom.vertices_len,AIG.Frame.inputs,Ribbon.prioritize_len]
  omega

def closedData (q : AIG.Frame.Done d is gs z) :=
  @AIG.Frame.data I G q.T _ _ q.eq d is gs q.net q.mark z q.plan

theorem closedEq (q : AIG.Frame.Done d is gs z) :
    (closedData q).seq.length+1 = 52 + 8*is.seq.length + 98*gs.seq.length +
      4*(q.plan.ties+q.plan.columns) :=
  @root_length I G q.T _ _ q.eq d is gs q.net q.mark z q.plan

def closedSpan (q : AIG.Frame.Done d is gs z) (m s : Nat) :=
  letI := q.eq
  span (closedData q) m s

theorem closedSpan_le (q : AIG.Frame.Done d is gs z) (m s : Nat) :
    closedSpan q m s ≤ 4000000*((m+1)*(4*(closedData q).seq.length+2)*(s+1)) := by
  letI := q.eq
  exact span_bound _ _ _

theorem braid_length (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :
    let q := AIG.Frame.braid d is gs z
    let c := (AIG.Frame.grid d is gs z).length
    let t := ports is gs
    2*c + t≤t*t ∧ (closedData q).seq.length + 1 =
      52 + 8 * is.seq.length + 98 * gs.seq.length + 4*t + 20*c := by
  let q := AIG.Frame.braid d is gs z
  have eq : 3*(constraints is gs).seq.length = ports is gs := by
    rw [(sizes is gs).2,ports]
    omega
  obtain ⟨ties,cols,bound,_,_⟩ := Ribbon.dimensions (formula d)
    (AIG.Frame.inputs is gs z) (constraints is gs) (AIG.Frame.ring is gs z)
  rw [eq] at ties bound
  refine ⟨bound,?_⟩
  have base := closedEq q
  refine base.trans ?_
  simp only [q,AIG.Frame.braid,vertices,AIG.Frame.grid,ties,cols]
  omega

def wireBound (is : Enum I) (gs : Enum G) :=
  52 + 8*is.seq.length + 98*gs.seq.length + 10*(ports is gs * ports is gs)

theorem braid_bound (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) (m s : Nat) :
    let q := AIG.Frame.braid d is gs z
    closedSpan q m s ≤
      16000000*((m+1)*wireBound is gs*(s+1)) := by
  let q := AIG.Frame.braid d is gs z
  let e := closedData q
  obtain ⟨gc,eq⟩ := braid_length d is gs z
  change e.seq.length+1 = _ at eq
  have sub : 4*e.seq.length+2 ≤ 4*wireBound is gs := by
    unfold wireBound
    omega
  refine Nat.le_trans (closedSpan_le q _ _) (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sub))) ?_)
  rw [← Nat.mul_assoc (m+1) 4,Nat.mul_comm (m+1) 4,Nat.mul_assoc 4,
    Nat.mul_assoc 4,← Nat.mul_assoc 4000000 4]
  exact Nat.le_refl _

#print axioms root_length
#print axioms braid_length
#print axioms braid_bound
end TileNet.Frame
