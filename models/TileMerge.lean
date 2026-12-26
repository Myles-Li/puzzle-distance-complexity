-- SPDX-License-Identifier: MIT
-- 交付给上下界共用的装配条件。方向 b 默认可用 true，所有断言也对 false 成立。
import TileBits
namespace TileNet
open DirectedTRVB Upper.Forge
variable {W : Type} [DecidableEq W] {e : Enum W} {d : Digraph W} {b : Bool}
  {a : Tiles.Map} {s m n bias : Nat}

def Ready (r : Grid.Kit) (n : Nat) (tags : Nat → Option Grid.Tag) :=
  Spec r n ∧ Named r ∧ Grid.Marked r tags ∧ Readable r tags

def span (e : Enum W) (m s : Nat) :=
  20*((16*(160*(m+1))-9)*count e + 2901*(m+1) + 100)*(65*s)+17

namespace Marking

variable (x : Marking e m)

theorem build (layout : Layout e d b a) (localOK : a.Verified (s:Int) P Q)
    (fib : a.Fibers P Q (rest e)) (low : bias≤1) (z : SwitchCost.Bits m)
    (bank : Nat → Grid.Parts) :
    Ready (x.kit d b bias z a bank) (span e m s) (x.wires.tags z) := by
  obtain ⟨spec,marked⟩ := Tiles.Map.Params.build (d:=x.params d b bias z)
    localOK fib (x.compatible layout low z) bank
  exact ⟨spec,x.named layout bias z bank,marked,x.readable d b bias z a bank⟩

theorem ranked (layout : Layout e d b a) (localOK : a.Verified (s:Int) P Q)
    (ranks : a.Ranks P Q (rest e)) (low : bias≤1) (z : SwitchCost.Bits m)
    (bank : Nat → Grid.Parts) :
    Ready (x.kit d b bias z a bank) (span e m s) (x.wires.tags z) :=
  x.build layout localOK (localOK.fibers_of_ranks ranks) low z bank

theorem quiet_tags (e : Enum W) (z : SwitchCost.Bits 0) (j : Nat) :
    (quiet e).wires.tags z j=none := rfl

theorem quiet_board (layout : Layout e d b a) (localOK : a.Verified (s:Int) P Q)
    (fib : a.Fibers P Q (rest e)) (bank : Nat → Grid.Parts) :
    let r := (quiet e).kit d b 1 (fun _ => false) a bank
    Ready r (span e 0 s) (fun _ => none) ∧ r.bias=1 ∧ r.M=0 ∧ ∀ j, r.post j=none := by
  exact ⟨(quiet e).build layout localOK fib (Nat.le_refl 1) (fun _ => false) bank,rfl,rfl,
    fun _ => rfl⟩

end Marking

-- 直接入口。不需要输入任何已装配的 Kit、全局边、交口图证书或接入树上的读数。
theorem assemble_true (e : Enum W) (d : Digraph W) (a : Tiles.Map) (s : Nat)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest e))
    (real : ∀ v, a.real v ↔ DirectedTRVB.real e v)
    (covers : ∀ h, Junction.within ((graph e d true).legs (idHub e h))
      (a.hub (idHub e h)).ids)
    (signal : Fin m → Edge W) (one : Marked.Injective (fun j => (signal j).1))
    (remote : ∀ j, (signal j).1≠none) (low : bias≤1) (z : SwitchCost.Bits m)
    (bank : Nat → Grid.Parts) :
    let x := Marking.by_sources e signal one remote
    let r := x.kit d true bias z a bank
    Spec r (span e m s) ∧ Named r ∧ Grid.Marked r (x.wires.tags z) ∧
      Readable r (x.wires.tags z) :=
  (Marking.by_sources e signal one remote).build ⟨real,covers⟩ localOK fib low z bank

theorem span_bound (e : Enum W) (m s : Nat) :
    span e m s ≤ 4000000*((m+1)*(4*e.seq.length+2)*(s+1)) := by
  let seed : Tiles.Map.Params :=
    ⟨m,0,count e,P,Q,rest e,⟨fun _ => [],fun _ => 0⟩,fun _ => none⟩
  exact seed.size_bound s

#print axioms Marking.build
#print axioms Marking.quiet_board
#print axioms assemble_true
#print axioms span_bound
end TileNet

