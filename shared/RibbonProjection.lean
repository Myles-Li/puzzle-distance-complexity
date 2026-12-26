-- SPDX-License-Identifier: MIT
-- 场景投影到有向三次图。路径可能反向，单位边归属与全部内点分离均从场景继承。
import RibbonReverse
import RibbonPosition
set_option maxHeartbeats 700000
namespace Weave
open TileCharge RibbonLayout RibbonLayout.Scene DirectedTRVB DirectedTRVB.Cubic
variable {X C W : Type} {f : FrameDrawing X C} {cs : List Nat}
  {r : Route X C} {p q : Cell} {m : Nat}

theorem Route.has : (r.path f cs).Has p ↔ (line f cs r.piece).Has p := by
  unfold Route.path; simp only; split <;> simp
theorem Route.interior : (r.path f cs).Interior p ↔ (line f cs r.piece).Interior p := by
  unfold Route.path; simp only; split <;> simp
theorem Route.ends : (r.path f cs).End p ↔ (line f cs r.piece).End p := by
  unfold Route.path; simp only; split <;> simp
theorem Route.unit : (r.path f cs).At p q ↔ (line f cs r.piece).At p q := by
  unfold Route.path; simp only; split <;> simp
theorem Route.simple (h : (line f cs r.piece).Simple) : (r.path f cs).Simple := by
  unfold Route.path; simp only; split
  · exact h.rev
  exact h

def drawing (f : FrameDrawing X C) (cs : List Nat)
    (pos : Point W → Place X C) (arc : Link W → Route X C) : Drawing W where
  loc v := loc f cs (pos v)
  edge e := (arc e).path f cs

theorem drawing_valid {d : Digraph W} {pos : Point W → Place X C} {arc : Link W → Route X C}
    (scene : Scene.Valid f cs m)
    (live : ∀ v, (pos v).ok cs.length)
    (pinj : ∀ v w, pos v=pos w → v=w)
    (used : ∀ e, (arc e).piece.ok m cs.length)
    (ainj : ∀ e g, (arc e).piece=(arc g).piece → e=g)
    (start : ∀ e, ((arc e).path f cs).start=(drawing f cs pos arc).beginAt e)
    (finish : ∀ e, ((arc e).path f cs).finish=loc f cs (pos (Cubic.dst d e)))
    (root : ((arc (.rigid none)).path f cs).first=east) :
    (drawing f cs pos arc).Valid d (frameBound m cs.length) := by
  refine ⟨fun v => scene.vertices _ (live v),fun v => scene.off _ (live v),
    fun v w h => pinj v w (scene.unique _ _ (live v) (live w) h),
    fun e => Route.simple (r:=arc e) (scene.simple _ (used e)),?_,
    start,finish,root,?_,?_,?_⟩
  · intro e p hp
    exact scene.bounds _ (used e) _ (Route.has.mp hp)
  · intro e p h
    obtain ⟨a,b⟩ := scene.inner _ (used e) _ (Route.interior.mp h)
    exact ⟨a,fun v => b _ (live v)⟩
  · intro e g p a b ne
    have diff : (arc e).piece≠(arc g).piece := fun eq => ne (ainj _ _ eq)
    have h := scene.meet _ _ (used e) (used g) p (Route.has.mp a) (Route.has.mp b) diff
    exact ⟨Route.ends.mpr h.1,Route.ends.mpr h.2⟩
  intro e g p q a b
  exact ainj _ _ (scene.owner _ _ (used e) (used g) p q (Route.unit.mp a) (Route.unit.mp b))

end Weave
#print axioms Weave.drawing_valid
