-- SPDX-License-Identifier: MIT
import GeoWrap
/-! 由内区和引道的端点唯一性，得到一次上行、一次下行的全带结论。 -/
namespace Geo
set_option maxHeartbeats 1300000
variable {a h d : Int} {v : XY} {f g o : Flow}
open Classical
def rim (a h d : Int) :=
  compose (compose (leadUp a) (exitUp a h)) (compose (leadDown a h) (exitDown a d))

noncomputable def covering (a h d : Int) (o : Flow) : Flow :=
  fun v => if Interior a h d v then o v else rim a h d v

theorem up_bound (lo : 5≤h) (hi : h<d) (sf : Support (a+1) (a+4) 4 (a+1) (a+4) 4 f) :
    Upward a (passUp a h f) := by
  intro v
  by_cases z : Interior a h d v
  · rw [(up_inner lo hi sf z).1]
    rcases sf v with e|s
    · exact .inl e
    right; omega
  rcases (up_outer lo hi sf z).2 with e|m
  · exact .inl e
  right; unfold Rise at m; omega

theorem down_bound (lo : 5≤h) (hi : h<d)
    (sg : Support (a-1) (a+5) h (a-1) (a+4) (h+1) g)
    (rest : Quiet a (a+5) d g) :
    Downward a (passDown a h d g) := by
  intro v
  by_cases z : RearZone a h d v
  · rw [down_inner lo hi sg (.inr z)]
    rcases sg v with e|s
    · exact .inl e
    right; omega
  rcases (down_outer lo hi sg rest z).2 with e|m
  · exact .inl e
  right; unfold Fall at m; omega

theorem together (lo : 5≤h) (hi : h<d)
    (sf : Support (a+1) (a+4) 4 (a+1) (a+4) 4 f)
    (sg : Support (a-1) (a+5) h (a-1) (a+4) (h+1) g)
    (rest : Quiet a (a+5) d g)
    (eq : ∀ v,compose f g v=o v) (cost : ∀ v,(o v).cost=md v (o v).pos) (v : XY) :
    compose (passUp a h f) (passDown a h d g) v=covering a h d o v ∧
    (covering a h d o v).cost=md v (covering a h d o v).pos := by
  by_cases z : Interior a h d v
  · rw [covering, if_pos z]
    obtain ⟨first,frame⟩ := up_inner lo hi sf z
    refine ⟨?_,cost v⟩
    rw [←eq v]
    simp only [compose,first,down_inner lo hi sg frame]
  obtain ⟨first,data⟩ := up_outer lo hi sf z
  have safe : ¬RearZone a h d (passUp a h f v).pos := by
    rcases data with e|m
    · rw [e]; exact fun k => z (.inr k)
    exact m.2.2.2.2.2.2.1
  obtain ⟨second,ret⟩ := down_outer lo hi sg rest safe
  have same : compose (passUp a h f) (passDown a h d g) v=covering a h d o v := by
    rw [covering,if_neg z,rim,compose,compose]
    rw [←first,second]
  refine ⟨same,?_⟩
  rw [←same]
  rcases data with e|m
  · rw [e] at ret
    simp only [compose,e,Nat.zero_add]
    rcases ret with u|m
    · change passDown a h d g v=_ at u
      rw [u]; simp [md]
    exact m.2.2.2.2.2.2.2
  have none := m.2.2.2.2.2.2.2.1
  have u := ret.resolve_right (fun m => none m.1)
  simp only [compose,u,Nat.add_zero]
  exact m.2.2.2.2.2.2.2.2

end Geo
