-- SPDX-License-Identifier: MIT
-- 右下角行序标准盘，所有块曼哈顿位移至多二。输出规模以几何阵列和图大小计。
import TileTurn
import HammingMotion
namespace TileNet.Frame
open Physical PuzzleLogic AIG DirectedTRVB
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)} {f : ArcNet.Network B}
    {φ : Vertex (Option I) (Option G) → B} {a : Tiles.Map} {m s : Nat}
    (l : AIG.Layers d) (p : AIG.Frame.Program (Guard.circuit d) is gs none f φ)

def Small (n : Nat) (H : Prop) :=
  ∃ β : Pos n, ∃ A : Board n, StandardPromise β A H ∧
    ∀ u, TileCharge.MD (emb (A u)) (emb u)≤2

theorem standard (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    Small (span (AIG.Frame.data p) m s) (extendsSat l pick seed) := by
  obtain ⟨h⟩ := print p (obs pick) (obs_one one) seed layout localOK fib (Nat.le_refl 1)
  let β := origin (AIG.Frame.data p) m s
  have home : emb β=corner0 := rfl
  have promised := promise (one:=one) h l home
  exact ⟨_,_,promised.standard home,rotated_distance (h.placed.static home) h.kit.raw.cover⟩

theorem standard_bare (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    Small (span (AIG.Frame.data p) 0 s) (∃ x, eval l x=true) := by
  let pick : Fin 0 → I := Fin.elim0
  let seed : SwitchCost.Bits 0 := Fin.elim0
  have one : Marked.Injective pick := fun {j} => Fin.elim0 j
  have eq : extendsSat l pick seed = (∃ x, eval l x=true) := by
    apply propext
    exact ⟨fun ⟨x,v,_⟩ => ⟨x,v⟩,fun ⟨x,v⟩ => ⟨x,v,fun j => Fin.elim0 j⟩⟩
  rw [← eq]
  exact standard l p pick one seed layout localOK fib

theorem standard_ranks (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (ranks : a.Ranks P Q (rest (AIG.Frame.data p))) :
    Small (span (AIG.Frame.data p) 0 s) (∃ x, eval l x=true) :=
  standard_bare l p layout localOK (localOK.fibers_of_ranks ranks)

#print axioms standard
#print axioms standard_bare
#print axioms standard_ranks
end TileNet.Frame
