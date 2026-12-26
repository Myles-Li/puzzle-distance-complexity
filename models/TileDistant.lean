-- SPDX-License-Identifier: MIT
-- 对具体公式输出，不论是否可满足，都有线性远处的共同必经格。
import TileGrowth
namespace TileNet.Frame.Site
open AIG DirectedTRVB PuzzleLogic Physical TileCharge
variable {I G : Type} [DecidableEq I] [DecidableEq G] (d : Circuit I G)
    (ii : Enum (Option I)) (gg : Enum (Option G)) (l : Layers d)

theorem far_label (side : 7100≤AIG.Frame.side (Guard.circuit d) ii gg none) :
    let b := AIG.Frame.blueprint (Guard.circuit d) ii gg none
    let r := (deliver b l).restore
    ∃ x, r.board x≠x ∧ (r.n : Int) ≤ (MD (emb r.blank) (emb x) : Int) + 9100*stride b ∧
      99*r.n≤100*MD (emb r.blank) (emb x) := by
  let b := AIG.Frame.blueprint (Guard.circuit d) ii gg none
  let pick : Fin 0 → I := Fin.elim0
  have one : Marked.Injective pick := fun {i} => Fin.elim0 i
  obtain ⟨w,e⟩ := Distant.south (Guard.circuit d) ii gg none
  obtain ⟨x,wrong,far,ratio⟩ := far_start b (obs pick) (obs_one one) Fin.elim0 w e side
  dsimp only [deliver]
  rw [Instance.reload]
  change ∃ x, transform (beginBoard b pick one Fin.elim0) x≠x ∧
    (width b 0 : Int) ≤ (MD (emb (turn (home b 0))) (emb x) : Int) + 9100*stride b ∧
    99*width b 0≤100*MD (emb (turn (home b 0))) (emb x)
  change beginBoard b pick one Fin.elim0 x≠x at wrong
  exact ⟨turn x,by simp [wrong],by rw [turn_distance]; exact far,by rw [turn_distance]; exact ratio⟩

end TileNet.Frame.Site
namespace TileNet.Formula
open AIG DirectedTRVB PuzzleLogic Physical TileCharge TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

def Large (s n d : Nat) := 99*n≤100*d ∧ (710+390*s)*(n-d)≤7*n

theorem corner_distance :
    let r := (puzzle q).restore
    ∃ z, r.board z≠z ∧ Large q.size r.n (MD (emb r.blank) (emb z)) := by
  have side : 7100≤sideLength q := by have q0 := lower_side q; omega
  obtain ⟨x,wrong,far,ratio⟩ :=
    Site.far_label (chip q).net (rows q) (columns q) (chip q).schedule side
  exact ⟨x,wrong,ratio,relative q far⟩

#print axioms corner_distance
end TileNet.Formula

