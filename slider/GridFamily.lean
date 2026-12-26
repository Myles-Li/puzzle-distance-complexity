-- SPDX-License-Identifier: MIT
import GridFixed

/-!
固定一次制造全族棋盘。保留同一空位、端口、管道几何和普通方块，
按逻辑位序给开关翻转。以下接口无需额外接触或计费假设。
-/
namespace Grid
open TileCharge Physical SwitchCost Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {z y : Bits m}

structure Family (w : Wires m) (k : Kit) (n : Nat) where
  spec : Spec k n
  seed : Bits m
  slots : Marked k (w.tags seed)
  factory : Factory k

namespace Family
variable (a : Family w k n)

def forInput (z : Bits m) : Factory (w.retarget k z) :=
  retargetFactory (w.mask k z) a.factory

def kit (z : Bits m) := (a.forInput z).kit

theorem marked (z : Bits m) : Marked (a.kit z) (w.tags z) :=
  (a.slots.retarget z).bank ((a.forInput z).bank none)

theorem template (z : Bits m) : Spec (a.kit z) n :=
  (a.forInput z).spec (reset_spec _ a.spec)

theorem ready (z : Bits m) : (a.kit z).Ready n :=
  (a.forInput z).ready (reset_spec _ a.spec)

def plain := (a.kit (fun _ => false)).quiet

theorem shared (z : Bits m) (t : Mark) :
    t ∈ a.plain ↔ t ∈ (a.kit z).quiet := by
  let f := w.mask k (fun _ => false)
  let g := w.mask k z
  exact ⟨stable_quiet f g a.factory a.spec,stable_quiet g f a.factory a.spec⟩

end Family

namespace Family
variable (a : Family w k n)

def live (i : Fin m) := w.live (fun _ => false) (a.kit (fun _ => false)) i
def root (z : Bits m) := sorted (a.kit z).plan (w.ordered z (a.kit z) a.plain)
def input (β : Pos n) (z : Bits m) := (a.kit z).raw.paint β

theorem slot (z : Bits m) (i : Fin m) :
    w.live z (a.kit z) i = toggle (a.live i) (z i) :=
  rotate w k z i

theorem perm (z : Bits m) : Permutes (a.kit z).plan (w.ordered z (a.kit z) a.plain) :=
  (a.marked z).permutes (a.ready z) (quiet_once (a.ready (fun _ => false))) (a.shared z)

theorem bodies (z : Bits m) :
    (a.root z).body = a.plain ++ (order m).map (fun i => toggle (a.live i) (z i)) := by
  change a.plain ++ (order m).map (w.live z (a.kit z)) = _
  have eq : w.live z (a.kit z) = fun i => toggle (a.live i) (z i) := funext (a.slot z)
  rw [eq]

theorem off (z : Bits m) (t : Mark) (old : t ∈ a.plain) :
    (a.root z).sw.active t = false :=
  ((Kit.quiet_iff _ _).mp ((a.shared _ _).mp old)).2

theorem on (z : Bits m) (i : Fin m) :
    (a.root z).sw.active (toggle (a.live i) (z i)) = true := by
  rw [← a.slot]
  exact (a.marked z).live_on (a.ready z) i

theorem want (z : Bits m) (i : Fin m) :
    (a.root z).sw.want (toggle (a.live i) (z i)) = if z i then w.right i else w.left i := by
  rw [← a.slot]
  exact (a.marked z).live_want (a.ready z) i

theorem static {β : Pos n} (home : emb β = corner0) (z : Bits m) :
    RootStatic (a.root z) β (a.input β z) :=
  (a.perm z).static ((a.ready z).static home)

theorem cover (z : Bits m) : ∀ x, (a.root z).tube x ≠ none →
    ∃ t, t ∈ (a.root z).marks ∧ x ∈ t.labels :=
  (a.perm z).cover (a.kit z).raw.cover

end Family


namespace Family
variable (a : Family w k n)

theorem graph (z : Bits m) : (a.kit z).g = k.g := rfl
theorem unfolded (r : Kit) (i : Bool) : r.plan.remaining i = r.Q (!i) :: r.rest := rfl
theorem remaining (z : Bits m) (i : Bool) : (a.kit z).plan.remaining i = k.plan.remaining i := by
  rw [unfolded,unfolded]
  rfl

theorem dual (z : Bits m) {i : Bool} {vs : List Nat}
    (tree : Junction.Tree k.g (k.plan.remaining i) vs)
    {d : Upper.Network.Dual} (dec : Assembly (a.kit z) i vs d) :
    d.Static (a.root z) i vs n := by
  have exactTree : Junction.Tree (a.kit z).g ((a.kit z).plan.remaining i) vs := by
    rw [a.graph,a.remaining]
    exact tree
  have old := dec.static (a.ready z) (a.template z) exactTree
  exact (a.perm z).dual old

theorem width (z : Bits m) :
    flaggedCount (a.root z).sw.active (a.root z).body = m :=
  ((a.perm z).count (a.ready z).fresh _).trans ((a.marked z).active (a.ready z))

theorem hamming (z : Bits m) {vs : List Nat} (code : w.Reads vs y) :
    (a.root z).sw.distance vs (a.root z).body = SwitchCost.distance z y :=
  ((a.perm z).count (a.ready z).fresh _).trans ((a.marked z).distance (a.ready z) code)

theorem named (z : Bits m) (source : Named k) : Named (w.retarget k z) := source

theorem alternating (z : Bits m) (source : Alternating k) : Alternating (w.retarget k z) := by
  intro j u tag
  cases e : k.post j with
  | none =>
    change (k.reset _).post j = some u at tag
    rw [reset_none _ e] at tag
    contradiction
  | some t =>
    change (k.reset _).post j = some u at tag
    rw [reset_some _ e] at tag
    rw [← Option.some.inj tag]
    exact source j t e

#print axioms bodies
#print axioms static
#print axioms dual
#print axioms width
#print axioms hamming
end Family

end Grid
