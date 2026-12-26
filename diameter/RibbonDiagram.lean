-- SPDX-License-Identifier: MIT
-- 实际弧的首末端、互异与根端口次序，导出下游所需的 Drawing.Valid 和 RootOrder。
import RibbonGrid
namespace Weave.Joined
open ArcNet Marked Bosboom RibbonLayout Scene DirectedTRVB Cubic
variable {X C : Type} [DecidableEq X] [DecidableEq C] {j : Job X C} {t c : Nat}
  (b : Joined j t c) {a : FrameDrawing X C}
  (h : a.Valid j.u j.cs.length)

theorem used (e : Link b.W) : (b.arc e).piece.ok j.u.columns j.cs.length := by
  cases e with
  | free e => exact (optional_ok j.u (e := (b.fromA e.1,e.2)) (b.liveA e.1)).1
  | rigid v => exact locked_ok h j.schedule (b.joined v)

theorem start (e : Link b.W) :
    ((b.arc e).path a j.cs).start = (b.diagram a).beginAt e := by
  cases e with
  | free e => exact optional_start h (b.fromA e.1,e.2)
  | rigid v =>
    rw [arc,locked_start h j.schedule (b.joined v)]
    cases v with
    | none => rw [if_pos b.rootA]; rfl
    | some v => rw [if_neg (b.elsewhere v)]; rfl

theorem finish (e : Link b.W) :
    ((b.arc e).path a j.cs).finish = Scene.loc a j.cs (b.pos (Cubic.dst b.dig e)) := by
  cases e with
  | free e =>
    rw [arc,optional_finish h,b.nextA]
    rfl
  | rigid v => exact locked_finish h j.schedule (b.joined v)

theorem root_route : b.arc (.rigid none) = ⟨.frame (.link (.var j.u.root)),false⟩ :=
  locked_root h j.schedule (b.joined none) b.rootA

theorem root_free (r : Bool) :
    b.arc (.free (none,r)) =
      ⟨.frame (if r then .entry j.u.root else .outer j.u.root),false⟩ := by
  change Weave.optional j.u (b.fromA none,r) = _
  rw [b.rootA,optional_root]

theorem first : ((b.arc (.rigid none)).path a j.cs).first = east := by
  rw [b.root_route h]
  exact h.root

theorem root_loc :
    (b.diagram a).loc (none,true) = a.loc (.varIn j.u.root) := by
  change Scene.loc a j.cs (place true (b.fromA none)) = _
  rw [b.rootA]
  rfl

theorem orientation : (b.diagram a).RootOrder := by
  refine ⟨?_,?_,?_⟩
  · change ((b.arc (.rigid none)).path a j.cs).last = _
    rw [b.root_route h,b.root_loc]
    exact h.west
  · change ((b.arc (.free (none,false))).path a j.cs).first = _
    rw [b.root_free,b.root_loc]
    exact h.north
  · change ((b.arc (.free (none,true))).path a j.cs).first = _
    rw [b.root_free,b.root_loc]
    exact h.right

variable (top : OneColumn j.u.topColumn) (bot : OneColumn j.u.botColumn)
    (g : Scene.Valid a j.cs j.u.columns)

theorem apart (v : Option b.W) (e : Edge b.W) :
    (b.arc (.rigid v)).piece ≠ (b.arc (.free e)).piece := by
  intro he
  have q : ¬ freePiece (b.arc (.rigid v)).piece := locked_free h j.schedule (b.joined v)
  rw [he] at q
  exact q (optional_ok j.u (e := (b.fromA e.1,e.2)) (b.liveA _)).2

theorem uniqueRigid (v w : Option b.W)
    (he : (b.arc (.rigid v)).piece = (b.arc (.rigid w)).piece) : v = w := by
  have p : b.arc (.rigid v) = b.arc (.rigid w) :=
    congrArg (fun k => Route.mk k (lockedBack k)) he
  have eq := congrArg (fun z => (z.path a j.cs).finish) p
  change ((b.arc (.rigid v)).path a j.cs).finish =
    ((b.arc (.rigid w)).path a j.cs).finish at eq
  rw [b.finish h,b.finish h] at eq
  have d := g.unique _ _ (b.pos_ok _) (b.pos_ok _) eq
  have y := b.pos_unique top bot _ _ d
  exact congrArg Prod.fst y

theorem uniqueFree (e f : Edge b.W)
    (he : (b.arc (.free e)).piece = (b.arc (.free f)).piece) : e=f := by
  have eq := optional_inj j.u (e := (b.fromA e.1,e.2)) (f := (b.fromA f.1,f.2)) he
  have r := congrArg Prod.snd eq
  exact Prod.ext (b.uniqueA top bot (congrArg Prod.fst eq)) r

theorem arc_unique (e f : Link b.W)
    (he : (b.arc e).piece = (b.arc f).piece) : e=f := by
  cases e with
  | rigid v =>
    cases f with
    | rigid w => exact congrArg Link.rigid (b.uniqueRigid h top bot g v w he)
    | free f => exact False.elim (b.apart h v f he)
  | free e =>
    cases f with
    | rigid v => exact False.elim (b.apart h v e he.symm)
    | free f => exact congrArg Link.free (b.uniqueFree top bot e f he)

theorem valid : (b.diagram a).Valid b.dig (frameBound j.u.columns j.cs.length) :=
  drawing_valid g b.pos_ok (b.pos_unique top bot) (b.used h)
    (b.arc_unique h top bot g) (b.start h) (b.finish h) (b.first h)

end Weave.Joined
#print axioms Weave.Joined.valid
#print axioms Weave.Joined.orientation


