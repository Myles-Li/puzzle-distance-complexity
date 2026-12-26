-- SPDX-License-Identifier: MIT
-- 在同一张盘上为任意接入树打开全部所需入口。
import Exposure

namespace Upper.Forge
open TileCharge Lattice Pipe Units Network
open Grid (Kit Post Scale)
open Physical (Pos Walk emb corner0 BothEnds)

namespace Factory
variable {r : Kit} {n v j : Nat} {i : Bool} {vs : List Nat} {β : Pos n}
variable (a : Factory r)

def chart (v : Nat) : Router :=
  let t := Grid.port r.size (r.drawing.fork v)
  ⟨t,fun d => centerIndex (a.axis (num t d)) d⟩

def machine (i : Bool) (vs : List Nat) : Network.Dual :=
  ⟨a.bank (some (i,vs)),a.chart,a.center.shell,a.center.wire,
    fun l => (a.head l).shell,fun l => (a.head l).wire⟩

theorem starts (h : Spec r n) (i : Bool) (vs : List Nat) :
    (a.machine i vs).Heads r.plan i := by
  refine ⟨a.center.wound,a.center.first i h,fun l => (a.head l).wound,
    (a.head i).west h,(a.head i).foot h,a.main _,?_,?_,fun _ => a.off _⟩
  · have eq := a.side h (some (i,vs)) i
    rw [show remote (some (i,vs)) i = false by simp [remote]] at eq
    exact eq
  have eq := a.side h (some (i,vs)) (!i)
  rw [show remote (some (i,vs)) (!i) = true by cases i <;> rfl] at eq
  exact eq

theorem each_side (h : Spec r n) (names : Named r) (alternates : Alternating r)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) (mem : v ∈ vs) (d : Side) :
    let p := mouth r.size r.plan.D (r.drawing.fork v) d
    let j := num (a.chart v).port d
    Serves (a.bank (some (i,vs)) j) p (a.axis j) d.opp (j ∈ r.plan.remaining i) := by
  let f := r.drawing.fork v
  let j := num (Grid.port r.size f) d
  have real := Grid.real_selected h tree v mem
  have pin := mouth_pin r.size f d
  have id : j ∈ r.ids :=
    names v real _ ((h.drawing.list _ real _).mpr (Coarse.Fork.pin_mem pin))
  have loc := mouth_run h real rfl pin (arm_selected h alternates tree mem pin)
  apply a.serves h id loc
  intro occupied
  have hit := stamp_print (a.printed h id occupied).2
  exact h.frame.no_tube real (mouth_open _ _ r.plan.positive _ _ _) hit

theorem ports (h : Spec r n) (names : Named r) (alternates : Alternating r)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) (mem : v ∈ vs) :
    (a.chart v).Installed r.plan.D (a.bank (some (i,vs))) (r.plan.remaining i) := by
  refine ⟨fun d => center_valid _ _,?_,?_⟩
  · intro d k lo hi
    exact (a.each_side h names alternates tree mem d).1 _ (across_four _ _ _ _ _ lo hi)
  intro d needed
  have door := (a.each_side h names alternates tree mem d).2 needed
  rw [← center_at] at door
  exact door

theorem relabel {u : Dual} {d e : Physical.RootPlan} (heads : u.Heads d i)
    (dep : e.depth = d.depth) (tips : e.tip = d.tip)
    (P : e.P = d.P) (Q : e.Q = d.Q) (ids : e.ids = d.ids) : u.Heads e i := by
  refine ⟨heads.mid,?_,heads.core,?_,?_,?_,?_,?_,?_⟩
  · rw [dep];exact heads.bend
  · rw [tips];exact heads.face
  · rw [tips];exact heads.foot
  · rw [P];exact heads.trunk
  · rw [tips,Q];exact heads.chosen
  · rw [tips,Q];exact heads.other
  · rw [ids];exact heads.domain

theorem swap_stars {d e : Physical.RootPlan} {p : Cell} (h : Grid.Stars d i p)
    (tip : e.tip i = d.tip i) : Grid.Stars e i p := by
  unfold Grid.Stars at *
  rw [tip]
  exact h

theorem fixed_geometry (r : Kit) (bank : Nat → Net) :
    let k := {r with bank := bank}
    k.plan.depth = r.plan.depth ∧ k.plan.tip = r.plan.tip ∧
    k.plan.P = r.plan.P ∧ k.plan.Q = r.plan.Q ∧ k.plan.ids = r.plan.ids := by
  exact ⟨rfl,by funext; rfl,rfl,rfl,rfl⟩

theorem assembled (h : Spec r n) (names : Named r) (alternates : Alternating r)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    Grid.Assembly a.kit i vs (a.machine i vs) := by
  obtain ⟨depth,tip,P,Q,ids⟩ := fixed_geometry r (a.bank none)
  refine ⟨relabel (a.starts h i vs) depth tip P Q ids,
    a.packed h _,a.same h _,?_,fun _ _ => rfl,fun v hv => a.ports h names alternates tree hv,
    a.fee h i vs⟩
  intro j mem p hit
  rcases a.dots h j mem p hit with ⟨side,star⟩ | gap
  · exact Or.inl ⟨side,swap_stars star (e := a.kit.plan) (congrFun tip _)⟩
  exact Or.inr gap

theorem furnished (h : Spec r n) (names : Named r) (alternates : Alternating r) :
    Grid.Furnished a.kit :=
  fun _ _ tree => ⟨_,a.assembled h names alternates tree⟩

theorem solve (h : Spec r n) (names : Named r) (alternates : Alternating r)
    (home : emb β = corner0) (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    ∃ qs, Walk β (a.kit.raw.paint β) β qs id β ∧
      qs.length = a.kit.plan.cost i vs ∧ BothEnds β qs i :=
  (a.assembled h names alternates tree).solve (a.ready h) (a.spec h) home tree

#print axioms starts
#print axioms ports
#print axioms assembled
#print axioms furnished
#print axioms solve

-- MARKER
end Factory
end Upper.Forge
