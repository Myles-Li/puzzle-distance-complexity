-- SPDX-License-Identifier: MIT
-- 真实固定实例。Instance 中携带盘边长、右下角空位、每格数字和参考解的具体坐标列表。
import TileTrace
import TileWitness
namespace TileNet.Frame
open AIG DirectedTRVB Physical PuzzleLogic

structure Instance where
  n : Nat
  blank : Pos n
  board : Board n
  path : List (Pos n)

def Instance.Valid (u : Instance) (H : Prop) :=
  Witness u.blank u.board u.path H ∧ ∀ i, TileCharge.MD (emb (u.board i)) (emb i)≤2

namespace Site
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)} {m : Nat}
    (b : AIG.Frame.Blueprint (Guard.circuit d) ii gg none) (l : Layers d)
    (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m)

def output : Instance :=
  ⟨width b m,turn (home b m),transform (beginBoard b pick one seed),
    (trace b pick one seed l).map turn⟩

theorem output_ok :
    (output b l pick one seed).Valid (extendsSat l pick seed) := by
  letI := b.q.eq
  let h := paper b pick one seed
  have st := h.placed.static (at_corner b m)
  obtain ⟨walk,len,ends,avoid,proper⟩ := trace_ok b pick one seed l
  have short := saves (one:=one) h l (at_corner b m)
  change (trace b pick one seed l).length=h.kit.plan.reference at len
  change (∃ w, Walk (home b m) (beginBoard b pick one seed) (home b m) w id (home b m) ∧
    w.length<h.kit.plan.reference) ↔ extendsSat l pick seed at short
  rw [← len] at short
  unfold Instance.Valid output
  dsimp only
  refine ⟨rotated (β:=home b m) (A:=beginBoard b pick one seed)
    (qs:=trace b pick one seed l) (H:=extendsSat l pick seed) (at_corner b m) walk (trace_bound b pick one seed l) ends avoid proper short ?_,
    rotated_distance st h.kit.raw.cover⟩
  intro alt legal cheap
  rw [len] at cheap ⊢
  obtain ⟨gap,dir,away,_⟩ := legal.cheaper st rfl cheap
  exact ⟨gap,dir,away⟩

def decision : Instance :=
  output b l (m:=0) Fin.elim0 (fun {j} => Fin.elim0 j) Fin.elim0

theorem decision_ok :
    (decision b l).Valid (∃ x, eval l x=true) := by
  let empty : Fin 0 → I := Fin.elim0
  let none : SwitchCost.Bits 0 := Fin.elim0
  have one : Marked.Injective empty := fun {j} => Fin.elim0 j
  have eq : extendsSat l empty none = (∃ x, eval l x=true) := by
    apply propext
    exact ⟨fun ⟨x,v,_⟩ => ⟨x,v⟩, fun ⟨x,v⟩ => ⟨x,v,fun j => Fin.elim0 j⟩⟩
  rw [← eq]
  exact output_ok b l empty one none

theorem direct :
    let r := decision b l
    r.n≤polynomial ii gg 0 ∧ r.Valid (∃ x, eval l x=true) :=
  ⟨span_cap b 0,decision_ok b l⟩

#print axioms output_ok
#print axioms decision_ok
#print axioms direct
end Site
end TileNet.Frame
