-- SPDX-License-Identifier: MIT
-- 完整桥与框内逻辑弧的分离。桥的内点碰不到任何逻辑点或框内的整条逻辑弧。
import RibbonFullSafe
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

theorem full_inside (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Has p) (hh : h<cs.length)
    (z : Core.inside (center h (col cs h)) p) :
    ∃ d b, endpoint cs s d=.box h b ∧ (stub cs k h b d).Has p := by
  rcases full_cases g hs hp with w|⟨d,u⟩
  · exact False.elim (wire_outside g hs w hh z)
  obtain ⟨r,a,e,q⟩ := u
  have f : core h (col cs h) p := by
    simp only [core,Core.inside] at z ⊢
    omega
  have t : core r (col cs r) p := Core.bounds q
  obtain rfl := core_unique f t
  exact ⟨d,a,e,q⟩

theorem full_inside_inner (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Interior p) (hh : h<cs.length)
    (z : Core.inside (center h (col cs h)) p) :
    ∃ d b, (stub cs k h b d).Interior p := by
  obtain ⟨d,b,e,q⟩ := full_inside g hs (interior_has hp) hh z
  refine ⟨d,b,?_⟩
  rcases Core.has_cases q with (st|last)|ok
  · exfalso
    apply not_end (full_simple g hs k) hp
    rw [(stub_nice _ _ _ _ _).start] at st
    cases d
    · right
      change target cs s=.box h b at e
      rw [full_finish g hs,e]; exact st
    left
    change s=.box h b at e
    rw [full_start g hs,e]; exact st
  · rw [(stub_nice _ _ _ _ _).finish,stub_end] at last
    rw [last] at z
    exact False.elim (port_border cs k h b d z)
  exact ok

theorem full_point (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Interior p) (hh : h<cs.length) (v : Core.Vertex) :
    p ≠ Core.point (center h (col cs h)) v := by
  intro e
  subst p
  obtain ⟨_,_,u⟩ := full_inside_inner g hs hp hh (Core.point_inside _ _)
  exact Core.inner u v rfl

theorem full_internal {e : Core.Arc} (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Interior p) (hh : h<cs.length) (he : Core.Internal e) :
    ¬(Core.route (center h (col cs h)) e).Has p := by
  intro z
  obtain ⟨d,b,u⟩ := full_inside_inner g hs hp hh (Core.internal_inside he z)
  have eq : stubArc k b d=e := Core.isolate u z
  exact stub_not_internal k b d (eq.symm ▸ he)

theorem full_internal_inner {e : Core.Arc} (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Has p) (hh : h<cs.length) (he : Core.Internal e) :
    ¬(Core.route (center h (col cs h)) e).Interior p := by
  intro z
  obtain ⟨d,b,_,u⟩ := full_inside g hs hp hh (Core.internal_inside he (interior_has z))
  have eq : e=stubArc k b d := Core.isolate z u
  exact stub_not_internal k b d (eq ▸ he)

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.full_point
#print axioms RibbonLayout.Bridge.full_internal
#print axioms RibbonLayout.Bridge.full_internal_inner
