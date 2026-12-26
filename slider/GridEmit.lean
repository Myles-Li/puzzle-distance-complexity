-- SPDX-License-Identifier: MIT
import GridQuant
import TileEmit

/-!
显式制造同一族中的每一个棋盘。使用 Survey.scan 的工厂，保留其布线、
三循环模板与所有路径，再逐输入翻转桥块。外部不必提供任何蓝图或工厂。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r : Nat}

namespace Braid
open DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

variable (b : AIG.Frame.Blueprint d is gs z)
    (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def install : Family (Site.wiring b pick one) (Site.raw b pick one (zeros m) 0)
    (Site.width b m) :=
  let h := Site.checks b pick one (zeros m) (Nat.zero_le 1)
  ⟨h.1,zeros m,h.2.2.1,Site.factory b pick one (zeros m) (Nat.zero_le 1)⟩

def emit : Panel m := (install b pick one).panel (Site.at_corner b m)

theorem emit_size : (emit b pick one).side = Site.width b m := rfl

theorem emit_ok (l : AIG.Layers d) :
    Oriented (emit b pick one) (AIGModel l pick) (fun x => x z) := by
  letI := b.q.eq
  have h := Site.checks b pick one (zeros m) (Nat.zero_le 1)
  exact (install b pick one).oriented h.2.1 h.2.2.2 (Site.at_corner b m) rfl
    (Nat.le_refl _) (words b.q.plan pick one l (Site.map b))

#print axioms install
#print axioms emit
#print axioms emit_ok

end Braid

def compile (f : Statement m (Fin r)) : Panel m :=
  Braid.emit (draw f) (rawPin r) (raw_distinct r)

def direct (f : Form (PuzzleLogic.Raw m r)) : Panel m :=
  Braid.emit (route f) (rawPin r) (raw_distinct r)

theorem compile_ok (f : Statement m (Fin r)) :
    (compile f).side ≤ degreeFive m r f.size ∧ Complete (compile f) ∧
      (compile f).Valid (Holds f) := by
  have h := Braid.emit_ok (draw f) (rawPin r) (raw_distinct r) (rawLogic f).schedule
  exact ⟨tight_width f,h.complete,Embed.change h.valid (rawChange f)⟩

theorem direct_ok (f : Form (PuzzleLogic.Raw m r)) :
    (direct f).side ≤ extent m r f.size ∧ Oriented (direct f) (Directed f) Prod.fst := by
  have h := Braid.emit_ok (route f) (rawPin r) (raw_distinct r) (control f).schedule
  refine ⟨?_,h.change (directChange f) (fun _ _ => rfl) (fun _ _ => rfl)⟩
  change Site.width (route f) m ≤ extent m r f.size
  apply Nat.le_trans (Site.span_cap (route f) m)
  apply bound_mono m (x:=AIG.ports (rawEnum m r) (control f).gates)
  rw [AIG.ports,raw_size]
  have := (control_size f).1
  omega

#print axioms compile
#print axioms direct
#print axioms compile_ok
#print axioms direct_ok

end Grid
