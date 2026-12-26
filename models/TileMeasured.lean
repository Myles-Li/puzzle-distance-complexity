-- SPDX-License-Identifier: MIT
-- 同一参考解改用布尔管位表和交口数组。四次计费只包含图阶段列出的七项操作。
import TileCached
import RibbonWork
namespace TileNet.Frame.Site
open AIG DirectedTRVB PuzzleLogic Physical
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {is : Enum (Option I)} {gs : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) is gs none)

def reserve (I : Type) := Guard.extend true (fun _ : I => false)

def masked : Record × Nat :=
  let pick : Fin 0 → I := Fin.elim0
  let one : Marked.Injective pick := fun {j} => Fin.elim0 j
  let f := factory g (obs pick) (obs_one one) Fin.elim0 (Nat.le_refl 1)
  let β := home g 0
  let rows := Paint.emit f.kit.raw.marks β
  let path := f.emit true (g.maskedWitness (reserve I)) β
  (⟨width g 0,turn β,rows.1,path.map turn⟩,rows.2)

theorem masked_ok : masked g=buildOnce g := by
  unfold masked buildOnce
  rw [AIG.Frame.Blueprint.maskedWitness_eq,AIG.Frame.Blueprint.cachedWitness_eq]
  rfl

end TileNet.Frame.Site
namespace TileNet.Formula
open AIG PuzzleLogic TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

def run : Record × Nat := Site.masked (draw q)
def graphCharge := AIG.Frame.Work.tally (draw q) (Site.reserve (vars q))
def graphLimit (s : Nat) :=
  let t := lengthBound s
  5400*((t*t)*(t*t))

theorem graph_bound (x : Option (vars q) → Bool) :
    (AIG.Frame.Work.tally (draw q) x).sum ≤ graphLimit q.size := by
  have h := AIG.Frame.Work.counted (Guard.circuit (chip q).net) (rows q) (columns q) none x
  have p := Nat.mul_le_mul (terminals q) (terminals q)
  exact Nat.le_trans h (Nat.mul_le_mul_left 5400 (Nat.mul_le_mul p p))

theorem charged :
    (run q).1=puzzle q ∧
    (graphCharge q).sum≤graphLimit q.size ∧
    4*(run q).2≤(puzzle q).n*(puzzle q).n*((puzzle q).n*(puzzle q).n+8) ∧
    (Replay.check (run q).1).1=true ∧ (Replay.check (run q).1).2≤Replay.limit (puzzle q).n := by
  have same : run q=cached q := Site.masked_ok _
  rw [same,(cached_ok q).1]
  exact ⟨rfl,graph_bound q _,(cached_ok q).2,replay_full q⟩

#print axioms run
#print axioms graph_bound
#print axioms charged
end TileNet.Formula

