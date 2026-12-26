-- SPDX-License-Identifier: MIT
-- 外部路径的互斥、缝线和闭框交点。
import RibbonLayer
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
namespace RibbonLayout
open TileCharge Path Bend

theorem seam_inj {i j j' : Nat} {k l : Fin 4} (e : seam i j k=seam i j' l) :
    j=j' ∧ k=l := by
  have h := congrArg Prod.fst e
  simp only [seam,centerX,offset] at h
  constructor
  · omega
  exact Fin.ext (by omega)

namespace Leg
variable {c i j m : Nat} {k l : Fin 4} {s t : Leg} {p : Cell}

theorem bounds (h : (piece i c k s).Has p) (cs : c+2≤m) (fit : fits m s) :
    182≤p.1 ∧ p.1≤118+100*(m:Int) ∧ layerY i≤p.2 ∧ p.2≤layerY (i+1) := by
  have b := offset_bound k
  rw [has] at h
  cases s <;> simp only [shape,fits,dogSet,intoSet,awaySet,center,centerX,layerY,H] at h fit ⊢ <;> omega

theorem vertical (h : (piece i c k s).Has p) :
    layerY i≤p.2 ∧ p.2≤layerY (i+1) := by
  have b := offset_bound k
  rw [has] at h
  cases s <;> simp only [shape,dogSet,intoSet,awaySet,center,layerY,H] at h ⊢ <;> omega

theorem upper (h : (piece i c k s).Has p) (y : p.2=layerY i) :
    p=src i c k s := by
  have b := offset_bound k
  rw [has] at h
  cases s <;> apply Prod.ext <;>
    simp only [shape,dogSet,intoSet,awaySet,center,layerY,H,src,seam,south,west] at h y ⊢ <;> omega

theorem lower (h : (piece i c k s).Has p) (y : p.2=layerY (i+1)) :
    p=dst i c k s := by
  have b := offset_bound k
  rw [has] at h
  cases s <;> apply Prod.ext <;>
    simp only [shape,dogSet,intoSet,awaySet,center,layerY,H,dst,seam,north,eastPort] at h y ⊢ <;> omega

theorem hits_core (a : enabled c s) (h : (piece i c k s).Has p) (inside : core i c p) :
    (s=.enterA ∧ p=north i c k) ∨ (s=.enterB ∧ p=eastPort i c k) ∨
    (s=.leaveA ∧ p=south i c k) ∨ (s=.leaveB ∧ p=west i c k) := by
  have b := offset_bound k
  rw [has] at h
  cases s <;> simp [enabled,shape,dogSet,intoSet,awaySet,core,center,centerX] at h a inside ⊢
  · omega
  all_goals apply Prod.ext <;> simp only [north,south,eastPort,west,center,centerX] <;> omega

set_option maxHeartbeats 3800000 in
theorem disjoint (a : enabled c s) (b : enabled c t)
    (h : (piece i c k s).Has p) (g : (piece i c l t).Has p) :
    s=t ∧ k=l := by
  rw [has] at h g
  cases s <;> cases t <;>
    simp [enabled,shape,dogSet,intoSet,awaySet,center,centerX,offset] at h g a b ⊢
  all_goals try omega
  all_goals try exact Fin.ext (by omega)
  all_goals exact ⟨by omega,Fin.ext (by omega)⟩

theorem active_top (b : Bool) (h : (piece i c k (if b then .leaveA else .leaveB)).Has p) :
    layerY i<p.2 := by
  have l := offset_bound k
  rw [has] at h
  cases b <;> simp [shape,dogSet,awaySet,center] at h <;> omega

theorem active_bottom (b : Bool) (h : (piece i c k (if b then .enterA else .enterB)).Has p) :
    p.2<layerY (i+1) := by
  have l := offset_bound k
  rw [has] at h
  cases b <;> simp [shape,dogSet,intoSet,center,layerY,H] at h ⊢ <;> omega

end Leg
end RibbonLayout
#print axioms RibbonLayout.Leg.disjoint
#print axioms RibbonLayout.Leg.hits_core
#print axioms RibbonLayout.Leg.bounds
