-- SPDX-License-Identifier: MIT
-- 一次接入树对开关的读数。直连平行边的两端自动恰好保留一个。
import GridDual
import ContactTree

namespace Upper.Forge
open TileCharge
open Grid (Kit Post Tag)

/-- 端口表只引用印刷清单内的管号。 -/
def Named (r : Kit) :=
  ∀ v, r.drawing.real v → Junction.within (r.g.legs v) r.ids

def Alternating (r : Kit) :=
  ∀ j u, r.post j = some u → ∀ i vs, Junction.Tree r.g (r.plan.remaining i) vs →
    (u.cut.endId false ∈ vs ↔ u.cut.endId true ∉ vs)

def Readable (r : Kit) (tags : Nat → Option Tag) :=
  ∀ j t, tags j = some t → ∀ i vs, Junction.Tree r.g (r.plan.remaining i) vs →
    (t.first ∈ vs ↔ t.second ∉ vs)

def Paired (r : Kit) (tags : Nat → Option Tag) :=
  ∀ j t, tags j = some t → ∃ l, l ≠ j ∧ l ∈ r.g.legs t.first ∧ l ∈ r.g.legs t.second

def choice (vs : List Nat) (u : Post) : Bool := if u.Wanted ∈ vs then u.z else !u.z

variable {r : Kit} {n j v : Nat} {i b : Bool} {u : Post} {vs : List Nat}
variable {tags : Nat → Option Tag}

theorem choice_agrees (vs : List Nat) (u : Post) : u.Wanted ∈ vs ↔ choice vs u = u.z := by
  unfold choice
  split
  · simp_all
  · cases u.z <;> simp_all

theorem Alternating.from_end (correct : Alternating r)
    (tag : r.post j = some u) (tree : Junction.Tree r.g (r.plan.remaining i) vs)
    (sel : u.cut.endId b ∈ vs) : choice vs u = b := by
  have ends := correct j u tag i vs tree
  unfold choice Post.Wanted
  cases b <;> cases z : u.z <;> simp [z] at *
  all_goals first | simp [sel] | simp [ends.mp sel] | simp [mt ends.mp (by exact fun e => e sel)]

theorem Readable.alternating (marked : Grid.Marked r tags) (ok : Readable r tags) :
    Alternating r := by
  intro j u tag i vs tree
  rw [marked.code,Grid.signals] at tag
  cases eq : tags j with
  | none => simp [eq] at tag
  | some t =>
    simp [eq] at tag
    subst u
    have pair := ok j t eq i vs tree
    cases z : (r.drawing.fork t.first).high j <;>
      simp [Tag.post,Coarse.choose,Coarse.Fork.solo,z]
    · exact pair
    · exact ⟨fun v w => (pair.mp w) v, fun nv => Classical.byContradiction (fun w => nv (pair.mpr w))⟩

theorem Spec.fresh (h : Spec r n) (i : Bool) :
    Junction.distinct (r.plan.remaining i) := by
  have fresh := h.distinct
  refine ⟨?_,fresh.2.2.2⟩
  cases i
  · exact fresh.2.2.1
  exact fun e => fresh.2.1 (List.mem_cons.mpr (.inr e))

theorem Spec.has_leg (h : Spec r n)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) (mem : j ∈ r.rest) :
    ∃ v, v ∈ vs ∧ j ∈ r.g.legs v := by
  have init : j ∈ r.plan.remaining i := List.mem_cons.mpr (.inr mem)
  apply Classical.byContradiction
  intro none
  have nope : ∀ v, v ∈ vs → ∀ x, x ∈ r.g.legs v → x ≠ j :=
    fun v hv x hx eq => none ⟨v,hv,eq ▸ hx⟩
  have all := CutTree.covered tree (h.fresh i) (fun x => x ≠ j)
    (fun _ out eq => out (eq.symm ▸ init))
    (fun v hv x hx y hy => ⟨fun _ => nope v hv y hy,fun _ => nope v hv x hx⟩)
  exact all j rfl

theorem Paired.readable (h : Spec r n) (marked : Grid.Marked r tags) (extra : Paired r tags) :
    Readable r tags := by
  intro j t tag i vs tree
  obtain ⟨normal,ends⟩ := marked.ends _ _ tag
  obtain ⟨l,ne,left,right⟩ := extra _ _ tag
  constructor
  · intro begin finish
    obtain ⟨f,_,flat,unique⟩ := CutTree.separate tree (h.fresh i) _ begin j ends.first
    have eq := flat _ finish ends.distinct.symm j ends.second l right
    exact ne ((unique l left).mp (eq.mp ((unique j ends.first).mpr rfl)))
  · intro absent
    obtain ⟨v,sel,hit⟩ := h.has_leg tree normal
    rcases ends.only _ (Grid.real_selected h tree v sel) hit with rfl | rfl
    · exact sel
    exact False.elim (absent sel)

theorem Paired.alternating (h : Spec r n) (marked : Grid.Marked r tags) (extra : Paired r tags) :
    Alternating r := Readable.alternating marked (Paired.readable h marked extra)

theorem silent (none : ∀ j, r.post j = Option.none) : Alternating r := by
  intro j u tag
  simp [none] at tag

#print axioms Paired.alternating
#print axioms Readable.alternating
#print axioms Alternating.from_end

-- MARKER
end Upper.Forge
