-- SPDX-License-Identifier: MIT
-- 主框、内部盒与整桥的统一横向范围独立于交换层数。
import FrameIntegrated
import RibbonProjection
import RibbonRectangle
set_option maxHeartbeats 800000
namespace RibbonLayout.Frame
open TileCharge
variable {X C : Type} [DecidableEq X] [DecidableEq C]
  {u : FrameSpec X C} (a : Axes u) (n : Nat)
  {p : Cell} {e : FrameArc X C} {cs : List Nat}

def spanX (m : Nat) : Nat := 231+100*m

theorem zone_width (h : Zone a n p e) : p.1 < (spanX u.columns : Int) := by
  unfold spanX
  cases h with
  | beginAt => omega
  | above x =>
    have := group_bounds a x
    unfold U at *
    omega
  | corner => unfold U at *; omega
  | flat t =>
    have := horizontal_info a n t
    unfold U at *
    omega
  | post z b =>
    have := pillar_bound a z b
    unfold U at *
    omega
  | below j =>
    have : branchIn (u:=u) (j,.a)≤U u.columns := (pillar_bound a (j,.a) true).2
    unfold U at *
    omega

theorem loc_width (v : FrameVertex X C) :
    (loc a n v).1 < (spanX u.columns : Int) := by
  have := (vertex_track a n v).2.2
  unfold U at this
  unfold spanX
  omega

theorem edge_width (h : (route a n e).Has p) : p.1 < (spanX u.columns : Int) := by
  rcases classify a n h with ⟨_,rfl|⟨v,rfl⟩⟩|zone
  · simp [origin,spanX]; omega
  · exact loc_width _ _ _
  exact zone_width a n zone

theorem place_width (g : Bridge.Schedule u.columns cs) (v : Scene.Place X C)
    (hv : v.ok cs.length) :
    (Scene.loc (drawing a n) cs v).1 < (spanX u.columns : Int) := by
  cases v with
  | frame w => exact loc_width _ _ _
  | box i w =>
    have h := (corePoint (h:=i) g hv w).2.1
    unfold spanX
    change (Core.point (center i (Bridge.col cs i)) w).1 < _
    omega

theorem line_width (g : Bridge.Schedule u.columns cs) (e : Scene.Piece X C)
    (he : e.ok u.columns cs.length) (hp : (Scene.line (drawing a n) cs e).Has p) :
    p.1 < (spanX u.columns : Int) := by
  cases e with
  | frame f => exact edge_width a n (e:=f) hp
  | box i b =>
    have := (coreBound (h:=i) (b:=b) g he.1 hp).2.1
    unfold spanX; omega
  | bridge s k =>
    have := (Bridge.full_body (s:=s) (k:=k) g he hp).xmax
    unfold spanX; omega

theorem narrow_scene {W : Type} {pos : DirectedTRVB.Cubic.Point W → Scene.Place X C}
    {arc : DirectedTRVB.Cubic.Link W → Weave.Route X C} (g : Bridge.Schedule u.columns cs)
    (live : ∀ v, (pos v).ok cs.length)
    (used : ∀ e, (arc e).piece.ok u.columns cs.length) :
    (Weave.drawing (drawing a n) cs pos arc).Narrow (spanX u.columns) :=
  ⟨fun v => place_width a n g _ (live v),
   fun e _ h => line_width a n g _ (used e) (Weave.Route.has.mp h)⟩

end RibbonLayout.Frame
#print axioms RibbonLayout.Frame.narrow_scene
