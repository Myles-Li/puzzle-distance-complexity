-- SPDX-License-Identifier: MIT
-- 使用预制交口数组、根方向的选择表和单次物料生成，同时输出逐格查印的次数。
import TilePaint
import RibbonCache
namespace TileNet.Frame.Site
open AIG DirectedTRVB Physical PuzzleLogic
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum I} {gg : Enum G} {z : I}
    (b : AIG.Frame.Blueprint d ii gg z)

theorem cache_ok (l : Layers d) (x : I → Bool) :
    letI := b.q.eq
    b.cachedWitness x=Memo.tree l b.q.plan x := by
  letI := b.q.eq
  rw [AIG.Frame.Blueprint.cachedWitness_eq,Memo.tree_eq]
  exact AIG.Frame.witnessFast_ok l b.q.plan x

variable {is : Enum (Option I)} {gs : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) is gs none) (l : Layers d)

def buildOnce : Record × Nat :=
  let pick : Fin 0 → I := Fin.elim0
  let one : Marked.Injective pick := fun {j} => Fin.elim0 j
  let f := factory g (obs pick) (obs_one one) Fin.elim0 (Nat.le_refl 1)
  let β := home g 0
  let rows := Paint.emit f.kit.raw.marks β
  let easy := Guard.extend true (fun _ : I => false)
  let path := f.emit true (g.cachedWitness easy) β
  (⟨width g 0,turn β,rows.1,path.map turn⟩,rows.2)

theorem raw_marks (k : Grid.Kit) : k.plan.marks=k.raw.marks := rfl

theorem buildOnce_ok : (buildOnce g).1=deliver g l ∧
    4*(buildOnce g).2≤width g 0*width g 0*(width g 0*width g 0+8) := by
  let pick : Fin 0 → I := Fin.elim0
  have one : Marked.Injective pick := fun {j} => Fin.elim0 j
  let f := factory g (obs pick) (obs_one one) Fin.elim0 (Nat.le_refl 1)
  have ok := (checks g (obs pick) (obs_one one) Fin.elim0 (Nat.le_refl 1)).1
  have ready := f.ready ok
  have bill := Paint.cost (ready.static (at_corner g 0))
  rw [raw_marks f.kit] at bill
  refine ⟨?_,bill⟩
  letI := g.q.eq
  dsimp only [buildOnce,Paint.emit]
  rw [(Paint.rows_ok _ _ _).1,cache_ok g (Guard.layers l)]
  dsimp only [deliver,decision,output,Instance.save,beginBoard,trace,route,start,Grid.Raw.paint,put,
    Guard.extend]

#print axioms cache_ok
#print axioms buildOnce
#print axioms buildOnce_ok
end TileNet.Frame.Site

namespace TileNet.Formula
open PuzzleLogic TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

def cached : Record × Nat := Site.buildOnce (draw q)

theorem cached_ok :
    (cached q).1=puzzle q ∧
    4*(cached q).2≤(puzzle q).n*(puzzle q).n*((puzzle q).n*(puzzle q).n+8) :=
  Site.buildOnce_ok (draw q) (chip q).schedule

#print axioms cached
#print axioms cached_ok
end TileNet.Formula




