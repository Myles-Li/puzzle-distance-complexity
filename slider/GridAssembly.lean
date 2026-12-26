-- SPDX-License-Identifier: MIT
import GridChannels
import DualPlan
import RouteMap

/-!
连接给定实物管道与交口充填的上界。上下界使用同一个微块表。
候选树不同只改变构造路线所用的单格，不能改变任何三循环。
-/
namespace Grid
open TileCharge Physical Coarse Upper
open Upper.Units Upper.Network

def port (b : Scale) (t : Fork) := { table b t with origin := b.spot t.pos }

def Dot (k : Kit) (i : Bool) (j : Nat) (x : Cell) :=
  (j = k.Q (!i) ∧ Stars k.plan (!i) x) ∨
  ∃ u, k.post j = some u ∧ u.Gap k.size x

-- 输入已经各自完成局部几何的管网，合并后的任何两项互斥、全盘边界和总表在后面证明。
structure Assembly (k : Kit) (i : Bool) (vs : List Nat) (a : Dual) : Prop where
  heads : a.Heads k.plan i
  own : ∀ j, j ∈ k.ids → Units.Packed (a.bank j)
  fixed : ∀ j, j ∈ k.ids → ∀ m, Unit.box m ∈ a.bank j ↔ Unit.box m ∈ k.bank j
  dots : ∀ j, j ∈ k.ids → ∀ x, Unit.dot x ∈ a.bank j → Dot k i j x
  charts : ∀ v, k.drawing.real v → (a.chart v).port = port k.size (k.drawing.fork v)
  openPort : ∀ v, v ∈ vs → (a.chart v).Installed k.plan.D a.bank (k.plan.remaining i)
  fees : ∀ j, j ∈ k.rest → Compensated (k.plan.sw.miss vs) (a.bank j)

variable {k : Kit} {i : Bool} {vs : List Nat} {a : Dual} {j n v : Nat}
variable {x : Cell} {u : Post}

theorem assembly_zone (h : Assembly k i vs a) (rv : k.drawing.real v) :
    (a.chart v).zone k.plan.D x ↔ CrossZone k.size k.plan.D (k.drawing.fork v).pos x := by
  rw [Router.zone,h.charts v rv]
  rfl

theorem real_selected (spec : Forge.Spec k n) {us : List Nat} (tree : Junction.Tree k.g us vs) :
    ∀ v, v ∈ vs → k.drawing.real v := by
  induction tree with
  | done => simp
  | grow four _ _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact spec.allLegs _ four
    exact ih _ old

#print axioms assembly_zone
#print axioms real_selected

theorem zone_interior (s : Forge.Spec k n) (rv : k.drawing.real v) :
    k.size.L ≤ k.size.row (k.drawing.fork v).pos.1 ∧
    k.size.L ≤ k.size.row (k.drawing.fork v).pos.2 ∧
    k.size.row (k.drawing.fork v).pos.1 + k.size.L < n ∧
    k.size.row (k.drawing.fork v).pos.2 + k.size.L < n := by
  let f := k.drawing.fork v
  have w : (Forge.Segment.mk (westOf f.pos) false).Used k f.w := by
    have h := at_flip (s.actual v rv (westOf f.pos) f.w (.inl ⟨rfl,rfl⟩))
    have eq : (Forge.Segment.mk (westOf f.pos) false).high = f.pos := by
      simp [Forge.Segment.high,ahead,eastOf,westOf]
    rw [Forge.Segment.Used,eq]
    exact h
  have e : (Forge.Segment.mk f.pos false).Used k f.e :=
    s.actual v rv _ _ (.inr (.inl ⟨rfl,rfl⟩))
  have t : (Forge.Segment.mk (northOf f.pos) true).Used k f.n := by
    have h := at_flip (s.actual v rv (northOf f.pos) f.n (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    have eq : (Forge.Segment.mk (northOf f.pos) true).high = f.pos := by
      simp [Forge.Segment.high,ahead,southOf,northOf]
    rw [Forge.Segment.Used,eq]
    exact h
  have bot : (Forge.Segment.mk f.pos true).Used k f.s :=
    s.actual v rv _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  have left := (s.inside _ _ w).1
  have right := (s.inside _ _ e).2.2.1
  have top := (s.inside _ _ t).2.1
  have bottom := (s.inside _ _ bot).2.2.2
  simp only [Forge.Segment.high,ahead,westOf,northOf,eastOf,southOf,if_true,if_false,
    Scale.row_next,Bool.false_eq_true] at left right top bottom
  have a := k.size.step (n := 0) (m := f.pos.1) (by omega)
  have b := k.size.step (n := 0) (m := f.pos.2) (by omega)
  rw [Scale.row_zero] at a b
  change _ ≤ k.size.row f.pos.1 ∧ _ ≤ k.size.row f.pos.2 ∧
    k.size.row f.pos.1 + _ < _ ∧ k.size.row f.pos.2 + _ < _
  omega

theorem zone_on (s : Forge.Spec k n) (rv : k.drawing.real v)
    (z : CrossZone k.size k.plan.D (k.drawing.fork v).pos x) : On n x := by
  have ready := zone_interior s rv
  have bound := s.small.1
  have wide := k.size.wide
  have fat := k.size.thick
  unfold CrossZone at z
  rw [Upper.on_iff]
  omega

theorem reserved_on (s : Forge.Spec k n) (h : Reserved k.plan i x) : On n x := by
  have low := s.small.2.1
  have bound := s.room
  have wide := k.size.wide
  have fat := k.size.thick
  rw [Upper.on_iff]
  rcases h with root | star
  · have pos := root.shape
    have high := s.small.2.2 i
    cases i <;> simp [along,across] at pos <;> omega
  have pos := star.shape
  have high := s.small.2.2 (!i)
  have large := k.plan.tip_lo (!i)
  have sc := k.plan.large
  cases i <;> simp [along,across] at pos high large <;> omega

theorem gap_on (s : Forge.Spec k n) (code : k.post j = some u) (h : u.Gap k.size x) :
    On n x := by
  obtain ⟨_,part,_,across_pos⟩ := s.marks _ _ code
  have wire : (Forge.Segment.selected u).Used k j := part.wire
  have inside := s.inside _ _ wire
  have a : 0 < k.size.L := k.size.positive
  have b := k.size.step (n := -1) (m := u.cut.low.1)
    (by have left : 0 ≤ u.cut.low.1 := inside.1; omega)
  have c := k.size.step (n := -1) (m := u.cut.low.2)
    (by have up : 0 ≤ u.cut.low.2 := inside.2.1; omega)
  have empty : k.size.row (-1) + k.size.L = 0 := by
    rw [← Scale.row_next]
    exact k.size.row_zero
  have span := s.internal code
  unfold Post.Internal at span
  have thick := k.size.thick
  rw [Upper.on_iff]
  unfold Post.Gap Post.point Post.anchor at h
  split at h <;> cases eq : u.cut.axis <;>
    simp [Forge.Segment.selected,Forge.Segment.high,ahead,eastOf,southOf,along,across,eq,
      Scale.row_next] at inside h across_pos <;> omega

#print axioms zone_on
#print axioms reserved_on
#print axioms gap_on

end Grid
