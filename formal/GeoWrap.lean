-- SPDX-License-Identifier: MIT
import GeoRails
/-!
单带的中区与引道拼接。外侧第一遍移动过的牌在第二遍中全部静止。
-/
namespace Geo
set_option maxHeartbeats 950000
variable {a h d : Int} {v : XY} {f g : Flow}

theorem bypass {i j k : Flow} (p : i v=⟨v,0⟩) (r : k (j v).pos=⟨(j v).pos,0⟩) :
    compose i (compose j k) v=j v := by
  simp [compose,p,r]

theorem plain_skip {i j k : Flow} (p : j (i v).pos=⟨(i v).pos,0⟩) :
    compose i (compose j k) v=compose i k v := by
  simp [compose,p]

theorem up_inner (lo : 5≤h) (hi : h<d) (sf : Support (a+1) (a+4) 4 (a+1) (a+4) 4 f)
    (zone : Interior a h d v) :
    passUp a h f v=f v ∧ FrontSafe a h d (f v).pos := by
  have s : FrontSafe a h d (f v).pos := by
    rcases sf v with e|m
    · rw [e]
      unfold Interior FrontZone at zone
      simp only [FrontSafe]
      exact zone.elim (fun z => Or.inl (by omega)) Or.inr
    exact .inl m.2.2.2
  refine ⟨bypass ?_ ?_,s⟩
  · exact (lead_up lo hi a v).resolve_right (fun u => u.1 zone)
  apply (exit_up lo hi a (f v).pos).resolve_right
  intro m
  apply m.1
  unfold FrontSafe RearZone at s
  unfold HeadOff; omega

theorem up_outer (lo : 5≤h) (hi : h<d) (sf : Support (a+1) (a+4) 4 (a+1) (a+4) 4 f)
    (zone : ¬Interior a h d v) :
    passUp a h f v=compose (leadUp a) (exitUp a h) v ∧
    (passUp a h f v=⟨v,0⟩ ∨ Rise a h d v (passUp a h f v)) := by
  have no : ¬FrontZone a (leadUp a v).pos := by
    rcases lead_up lo hi a v with e|m
    · rw [e]; exact fun bad => zone (.inl bad)
    exact m.2.1
  have e : f (leadUp a v).pos=⟨(leadUp a v).pos,0⟩ := by
    apply (sf _).resolve_right
    exact fun m => no ⟨m.1,m.2.1,m.2.2.1⟩
  have eq : passUp a h f v=compose (leadUp a) (exitUp a h) v := plain_skip e
  refine ⟨eq,?_⟩
  rw [eq]
  rcases lead_up lo hi a v with e|m
  · simp only [compose,e,Nat.zero_add]
    exact (exit_up lo hi a v).imp_right (fun u => u.2)
  have endp := (exit_up lo hi a (leadUp a v).pos).resolve_right
    (fun h => h.1 m.2.2.1)
  right
  simpa only [compose,endp,Nat.add_zero] using m.2.2.2

theorem rear_act (sg : Support (a-1) (a+5) h (a-1) (a+4) (h+1) g)
    (rest : Quiet a (a+5) d g) (v : XY) :
    g v=⟨v,0⟩ ∨ (RearZone a h d v ∧ (g v).pos.1≤a+4) := by
  rcases sg v with e|r
  · exact .inl e
  by_cases b : v.1=a-1 ∨ (v.1=a+5 ∧ v.2≠d)
  · left; apply rest; omega
  right; unfold RearZone; omega

theorem down_inner (lo : 5≤h) (hi : h<d)
    (sg : Support (a-1) (a+5) h (a-1) (a+4) (h+1) g)
    (zone : FrontSafe a h d v) :
    passDown a h d g v=g v := by
  have off : ¬BackPath a h d v := by
    unfold FrontSafe RearZone at zone
    unfold BackPath; omega
  apply bypass
  · exact (lead_down lo hi a v).resolve_right (fun r => off r.1)
  apply (exit_down lo hi a _).resolve_right
  intro r
  rcases sg v with e|s
  · rw [e] at r; exact off r.1
  omega

theorem down_outer (lo : 5≤h) (hi : h<d)
    (sg : Support (a-1) (a+5) h (a-1) (a+4) (h+1) g) (rest : Quiet a (a+5) d g)
    (zone : ¬RearZone a h d v) :
    passDown a h d g v=compose (leadDown a h) (exitDown a d) v ∧
    (passDown a h d g v=⟨v,0⟩ ∨ (BackPath a h d v ∧ Fall a v (passDown a h d g v))) := by
  have no : ¬RearZone a h d (leadDown a h v).pos := by
    rcases lead_down lo hi a v with e|m
    · rw [e]; exact zone
    unfold RearZone; omega
  have e := (rear_act sg rest _).resolve_right (fun m => no m.1)
  have eq : passDown a h d g v=compose (leadDown a h) (exitDown a d) v := plain_skip e
  refine ⟨eq,?_⟩
  rw [eq]
  rcases lead_down lo hi a v with e|m
  · simp only [compose,e,Nat.zero_add]
    exact (exit_down lo hi a v).imp_right (fun u => ⟨u.1,u.2.2⟩)
  have endp := (exit_down lo hi a (leadDown a h v).pos).resolve_right
    (fun h => by omega)
  right
  simpa only [compose,endp,Nat.add_zero] using And.intro m.1 m.2.2

end Geo
