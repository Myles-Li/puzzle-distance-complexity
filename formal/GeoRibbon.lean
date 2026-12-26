-- SPDX-License-Identifier: MIT
import GeoLift
import GeoNetwork
/-!
从带内轨道接入边缘，再按从下到上、从上到下的次序拼装全部条带。
-/
namespace Geo
set_option maxHeartbeats 1200000
variable {n q : Nat} {a h d : Int} {f g : Flow}

theorem sound_passUp (top : 3≤a) (bot : a+6≤n) (lo : 5≤h) (hi : h≤n)
    (motion : Sound n (a+1,4) (a+1,h) f) :
    Sound n (a+6,1) (a-2,1) (passUp a h f) := by
  apply Sound.join (b:=(a+1,4))
  · apply Sound.join (b:=(a+1,1))
    all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega
  apply Sound.join motion
  apply Sound.join (b:=(a,h))
  · apply sound_line <;> simp [ClearRows.InBoard] <;> omega
  apply Sound.join (b:=(a,1))
  all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega

theorem sound_passDown (top : 3≤a) (bot : a+6≤n) (lo : 5≤h) (hi : h+1≤n)
    (motion : Sound n (a-1,h+1) (a+5,d) g) :
    Sound n (a-2,3) (a+6,3) (passDown a h d g) := by
  apply Sound.join (b:=(a-1,h+1))
  · apply Sound.join (b:=(a-1,3))
    all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega
  apply Sound.join motion
  apply Sound.join (b:=(a+5,3))
  all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega

theorem ribbon (two : 2≤q) (fit : 256*q≤n) (a : Int) (top : 3≤a) (bot : a+6≤n) :
    Ribbon n q a := by
  obtain ⟨o,run⟩ := corridor (n:=n) (q:=q) (a:=a) ⟨two,fit,top,bot⟩
  refine ⟨covering a (hinge q) (door q) o,?_⟩
  intro p
  have lo : 5≤hinge q := by unfold hinge; omega
  have hi : hinge q<door q := by unfold hinge door; omega
  have room : door q≤n := by unfold door; omega
  obtain ⟨f,g,up,dn,sf,sg,rest,eq,cost,read⟩ := run p
  have e := together lo hi sf sg rest eq cost
  refine ⟨_,_,sound_passUp top bot lo (by omega) up,sound_passDown top bot lo (by omega) dn,
    up_bound lo hi sf,down_bound lo hi sg rest,fun v => (e v).1,fun v => (e v).2,?_⟩
  intro i
  rw [(up_inner lo hi sf (v:=(a+1,144*(q:Int)+1+4*(i.val:Int)))
    (.inl (by simp only [FrontZone]; omega))).1]
  exact read i

theorem routes (two : 2≤q) (fit : 256*q≤n) : Network n q :=
  build_network two fit (ribbon two fit)

#print axioms ribbon
#print axioms routes
end Geo
