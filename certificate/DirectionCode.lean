-- SPDX-License-Identifier: MIT
-- 只保留粗图上的目标函数。普通管、拼圈顺序以及物理坐标都不出现在优化比较内。
import FromGrid

namespace Upper.Forge
open TileCharge Grid Physical Network
open SwitchCost (Bits distance)
variable {r : Kit} {n m : Nat} {i : Bool} {vs : List Nat} {β : Pos n}
variable {w : Wires m} {z y : Bits m}

def baseLength (k : Kit) : Nat :=
  k.plan.base + 2*(k.plan.fixed+k.plan.depth+1900*k.plan.scale)

def loss (bias : Nat) (w : Wires m) (z : Bits m) (i : Bool) (vs : List Nat) :=
  (if i then bias else 0) + distance z (bits w vs)

def chosen (k : Kit) (w : Wires m) (z : Bits m) (i : Bool) (vs : List Nat) :=
  Junction.Tree k.g (k.plan.remaining i) vs ∧
    ∀ j ws, Junction.Tree k.g (k.plan.remaining j) ws → loss k.bias w z i vs ≤ loss k.bias w z j ws

def feasible (k : Kit) := ∃ j ws, Junction.Tree k.g (k.plan.remaining j) ws

theorem distance_zero : distance z y = 0 ↔ z = y := by
  constructor
  · intro eq
    funext i
    have h := SwitchCost.below (fun i => (SwitchCost.miss z y i).toNat) i
    change _ ≤ distance z y at h
    rw [eq] at h
    cases a : z i <;> cases b : y i <;> simp [SwitchCost.miss,a,b] at h ⊢
  intro eq
  subst y
  simp [distance,SwitchCost.miss,SwitchCost.count,SwitchCost.total_zero]

structure Loaded (k : Kit) (n : Nat) (w : Wires m) (z : Bits m) : Prop where
  spec : Spec k n
  ready : k.Ready n
  hardware : Furnished k
  slots : Marked k (w.tags z)
  interpretation : Readable k (w.tags z)

theorem Factory.loaded (a : Factory r) (h : Spec r n) (names : Named r)
    (settings : Marked r (w.tags z)) (agree : Readable r (w.tags z)) : Loaded a.kit n w z :=
  ⟨a.spec h,a.ready h,a.furnished h names (Readable.alternating settings agree),
    a.marked settings,a.readable agree⟩

namespace Loaded
variable (h : Loaded r n w z)


theorem cost (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    r.plan.cost i vs = baseLength r + 2*loss r.bias w z i vs := by
  rw [readout h.slots h.ready h.interpretation tree]
  unfold baseLength loss rawCost RootPlan.tip
  change r.plan.base+2*(r.plan.fixed+r.plan.depth+(1900*r.plan.scale+
    (if i then r.bias else 0))+distance z (bits w vs)) = _
  omega

theorem best : Dual.Best r.plan i vs ↔ chosen r w z i vs := by
  constructor
  · rintro ⟨tree,opt⟩
    refine ⟨tree,?_⟩
    intro j ws alt
    have cmp := opt _ _ alt
    rw [h.cost tree,h.cost alt] at cmp
    omega
  rintro ⟨tree,opt⟩
  refine ⟨tree,?_⟩
  intro j ws alt
  rw [h.cost tree,h.cost alt]
  have := opt _ _ alt
  omega

theorem covered (bound : m ≤ r.M) : flaggedCount r.plan.sw.active r.plan.body ≤ r.plan.M :=
  Nat.le_trans (Nat.le_of_eq (h.slots.active h.ready)) bound

theorem first_exists (bound : m ≤ r.M) (home : emb β = corner0) (solved : feasible r) :
    (∃ qs, ShortestClosed β (r.raw.paint β) qs ∧ Dual.First qs i) ↔
      ∃ vs, chosen r w z i vs := by
  rw [Dual.first_some (h.ready.static home) r.raw.cover (h.covered bound)
    (drawn h.spec h.ready h.hardware) solved]
  exact exists_congr (fun _ => h.best)

theorem first_forced (bound : m ≤ r.M) (home : emb β = corner0) (solved : feasible r) :
    (∀ qs, ShortestClosed β (r.raw.paint β) qs → Dual.First qs i) ↔
      ∀ l vs, chosen r w z l vs → l = i := by
  rw [Dual.first_all (h.ready.static home) r.raw.cover (h.covered bound)
    (drawn h.spec h.ready h.hardware) solved]
  exact ⟨fun f j vs opt => f _ _ (h.best.mpr opt),fun f j vs opt => f _ _ (h.best.mp opt)⟩

theorem optimum (bound : m ≤ r.M) (home : emb β = corner0)
    (minimizer : chosen r w z i vs) :
    ∃ qs, ShortestClosed β (r.raw.paint β) qs ∧
      qs.length = baseLength r + 2*loss r.bias w z i vs ∧ BothEnds β qs i := by
  obtain ⟨qs,walk,len,ends⟩ := Dual.optimal_run (h.ready.static home) r.raw.cover
    (h.covered bound) (drawn h.spec h.ready h.hardware) (h.best.mpr minimizer)
  exact ⟨qs,walk,len.trans (h.cost minimizer.1),ends⟩

theorem exact (bound : m ≤ r.M) (home : emb β = corner0) (solved : feasible r)
    {qs : List (Pos n)} (legal : Walk β (r.raw.paint β) β qs id β) :
    ShortestClosed β (r.raw.paint β) qs ↔
      ∃ i vs, chosen r w z i vs ∧ qs.length = baseLength r + 2*loss r.bias w z i vs ∧
        BothEnds β qs i ∧ sideStep (!i) ∉ (β::qs).map emb := by
  rw [h.ready.optimal_iff h.spec home h.hardware (h.covered bound) solved legal]
  constructor
  · rintro ⟨l,ws,tree,len,first,avoid,least⟩
    exact ⟨l,ws,h.best.mp ⟨tree,least⟩,len.symm.trans (h.cost tree),first,avoid⟩
  rintro ⟨l,ws,opt,len,first,avoid⟩
  exact ⟨l,ws,opt.1,(h.cost opt.1).trans len.symm,first,avoid,(h.best.mpr opt).2⟩

theorem correct (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    r.plan.sw.distance vs r.plan.body = 0 ↔ z = bits w vs := by
  rw [h.slots.distance h.ready (reads h.interpretation tree),distance_zero]

theorem reference (home : emb β = corner0) (bias : r.bias = 1)
    (tree : Junction.Tree r.g (r.plan.remaining true) vs) (matchup : z = bits w vs) :
    ∃ qs, Walk β (r.raw.paint β) β qs id β ∧ qs.length = baseLength r + 2 ∧
      BothEnds β qs true ∧ ProperGeodesics β (r.raw.paint β) qs ∧
      (ShortestClosed β (r.raw.paint β) qs ↔
        ¬ ∃ ws, Junction.Tree r.g (r.plan.remaining false) ws ∧ z = bits w ws) ∧
      ∀ alt, Walk β (r.raw.paint β) β alt id β → alt.length < qs.length →
        alt.length + 2 = qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
  obtain ⟨qs,walk,len,ends,proper,opt,short⟩ :=
    Dual.reference (h.ready.static home) r.raw.cover (drawn h.spec h.ready h.hardware)
      bias tree ((h.correct tree).mpr matchup)
  have eq : r.plan.reference = baseLength r+2 := by
    unfold RootPlan.reference baseLength
    omega
  refine ⟨qs,walk,len.trans eq,ends,proper,?_,short⟩
  rw [opt]
  apply not_congr
  constructor
  · rintro ⟨ws,t,g⟩
    exact ⟨ws,t,(h.correct t).mp g⟩
  rintro ⟨ws,t,g⟩
  exact ⟨ws,t,(h.correct t).mpr g⟩

#print axioms Factory.loaded
#print axioms reference
#print axioms exact
#print axioms first_exists
#print axioms first_forced
#print axioms optimum

-- MARKER
end Loaded
end Upper.Forge
