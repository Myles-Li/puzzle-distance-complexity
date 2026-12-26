-- SPDX-License-Identifier: MIT
-- 完整桥的包围盒、开带及与各交换框内点的分离。
import RibbonFull
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

theorem core_limits (g : Schedule m cs) (hh : h<cs.length) (z : core h (col cs h) p) :
    182≤p.1 ∧ p.1≤118+100*(m:Int) ∧ yTop<p.2 ∧ p.2<yBottom cs.length := by
  have x := col_inside g hh
  simp only [core,center,centerX,layerY,H,yTop,yBottom] at z ⊢
  omega

theorem full_body (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Has p) : Body m cs k s p := by
  rcases full_cases g hs hp with w|⟨d,q⟩
  · exact wire_body g hs w
  obtain ⟨h,b,e,u⟩ := q
  have v := endpoint_valid g hs d
  rw [e] at v
  obtain ⟨l,r,lo,hi⟩ := core_limits (h:=h) (p:=p) g v (Core.bounds u)
  exact ⟨l,r,by omega,by omega,by intro; omega,by intro; omega⟩

theorem interior_has {a : Path} (hp : a.Interior p) : a.Has p := by
  obtain ⟨j,_,hj,e⟩ := hp
  exact ⟨j,Nat.le_of_lt hj,e⟩
theorem not_end {a : Path} (h : a.Simple) (u : a.Interior p) : ¬a.End p := by
  obtain ⟨j,hj,hj',rfl⟩ := u
  rintro (f|f)
  · have := h.inj j 0 (by omega) (by omega) f; omega
  have := h.inj j a.len (by omega) (by omega) f
  omega

theorem full_open (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Interior p) :
    182≤p.1 ∧ p.1≤118+100*(m:Int) ∧ yTop<p.2 ∧ p.2<yBottom cs.length := by
  have h := full_body g hs (interior_has hp)
  have bad := not_end (full_simple g hs k) hp
  refine ⟨h.xmin,h.xmax,?_,?_⟩
  · have le := h.ymin
    by_cases e : p.2=yTop
    · obtain ⟨j,x,eq⟩ := h.top e
      apply False.elim; apply bad; left; rw [full_start g hs,x]; exact eq
    omega
  have le := h.ymax
  by_cases e : p.2=yBottom cs.length
  · obtain ⟨j,x,eq⟩ := h.bottom e
    apply False.elim; apply bad; right; rw [full_finish g hs,x]; exact eq
  omega

theorem full_inBox (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Has p) :
    InBox (500+100*(m:Int)+H*(cs.length:Int)) p ∧ p≠origin := by
  obtain ⟨a,b,d,e,_,_⟩ := full_body g hs hp
  simp only [yTop,yBottom,H] at d e
  constructor
  · unfold InBox H; omega
  intro eq; rw [eq] at a; exact (by decide : ¬(182:Int)≤0) a

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.full_body
#print axioms RibbonLayout.Bridge.full_open
#print axioms RibbonLayout.Bridge.full_inBox
