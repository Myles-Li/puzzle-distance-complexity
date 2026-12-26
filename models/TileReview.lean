-- SPDX-License-Identifier: MIT
-- 单探针编译接口。每个实例都有合法显示解。若更短的分支失败，平局分支决定最短解图是否断开。
import TileProbe
namespace TileNet.Double
open TileNet.Frame Physical PuzzleLogic TileCharge
variable {n : Nat}

def Locked (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  Optimal (ordinary β) A w ∧ Tie.Other β A w

structure Review (r : Instance) (F G : Prop) : Prop where
  valid : r.Valid G
  free : ¬G → Tie.Cliques r.blank r.board r.path F

theorem Review.locked {r : Instance} {F G : Prop} (h : Review r F G) :
    Locked r.blank r.board r.path ↔ F∧¬G := by
  have ok := h.valid.1.best
  constructor
  · rintro ⟨best,another⟩
    have no := ok.mp best
    exact ⟨(h.free no).second.mp another,no⟩
  rintro ⟨f,g⟩
  exact ⟨ok.mpr g,(h.free g).second.mpr f⟩

theorem Review.network {r : Instance} {F G : Prop} (h : Review r F G) :
    (Optimal (ordinary r.blank) r.board r.path ∧ Tie.Disconnected r.blank r.board) ↔ F∧¬G := by
  have ok := h.valid.1.best
  constructor
  · rintro ⟨best,sep⟩
    have no := ok.mp best
    exact ⟨(h.free no).disconnected.mp sep,no⟩
  rintro ⟨f,g⟩
  exact ⟨ok.mpr g,(h.free g).disconnected.mpr f⟩

end TileNet.Double
namespace TileNet.Frame.Site
open AIG DirectedTRVB PuzzleLogic Physical TileCharge Double
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) ii gg none) (l : Layers d) (r : I)

def inspect : Record := (output g l (pick r) (one r) seed).save

theorem inspected :
    Review (inspect g l r).restore (Possible l r true) (Possible l r false) := by
  unfold inspect
  rw [Instance.reload]
  have review := output_ok g l (pick r) (one r) seed
  rw [propext (preset l r)] at review
  refine ⟨review,?_⟩
  intro no
  letI := g.q.eq
  let h := paper g (pick r) (one r) seed
  obtain ⟨ok,len,_,avoid,_⟩ := trace_ok g (pick r) (one r) seed l
  have bound := trace_bound g (pick r) (one r) seed l
  have inside := tied l r h (at_corner g 1) ok len bound avoid no
  dsimp only [output]
  exact inside.flip.cliques

theorem inspect_size :
    let v := inspect g l r
    v.cells.length=v.n*v.n ∧ v.pairs≤1+4*(v.n*v.n) ∧
    v.replay.1=true ∧ v.replay.2≤Record.limit v.n := by
  have h := output_ok g l (pick r) (one r) seed
  obtain ⟨a,b⟩ := Instance.save_len _ h
  exact ⟨a,b,Instance.replay_ok _ h⟩

#print axioms inspected
#print axioms inspect_size
end TileNet.Frame.Site

