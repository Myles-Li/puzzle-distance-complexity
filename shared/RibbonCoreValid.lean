-- SPDX-License-Identifier: MIT
-- 中心框的局部分离。边界只可能出现外接短段的末端。
import RibbonCoreSafe
namespace RibbonLayout.Core
open TileCharge
set_option maxHeartbeats 1500000

variable {c p q : Cell} {e f : Arc} {v w : Vertex} {a : Path}

def inside (c p : Cell) :=
  c.1-30 < p.1 ∧ p.1 < c.1+30 ∧ c.2-30 < p.2 ∧ p.2 < c.2+30

def closed (c p : Cell) :=
  c.1-30 ≤ p.1 ∧ p.1 ≤ c.1+30 ∧ c.2-30 ≤ p.2 ∧ p.2 ≤ c.2+30

def Internal : Arc → Prop
  | .stem .. | .exit .. => False
  | _ => True

theorem unique (h : point c v = point c w) : v = w := by
  cases v
  case' pivot i hi => cases hi
  case' wing i r t => cases r
  all_goals
    cases w
    case' pivot j hj => cases hj
    case' wing j s u => cases s
  all_goals
    simp [point,shift,stripe,offset,fin_eq] at h ⊢ <;> omega

theorem point_inside (c : Cell) (v : Vertex) : inside c (point c v) := by
  cases v
  case' pivot i hi => cases hi
  case' wing i r t => cases r
  all_goals
    simp [point,shift,stripe,offset,inside]
    omega

theorem inner (h : (route c e).Interior p) (v : Vertex) : p ≠ point c v := by
  rintro rfl
  have a := strictly h
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    cases v
    case' pivot j hj => cases hj
    case' wing j s u => cases s
  all_goals
    simp [point,band,dir,offset,low,high,rim,shift,stripe] at a
    omega

theorem bounds (h : (route c e).Has p) : closed c p := by
  have a := enclosed h
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    simp [closed,band,dir,offset,low,high,rim,shift,stripe] at a ⊢
    omega

theorem border (h : (route c e).Has p) (out : ¬inside c p) :
    ¬Internal e ∧ p = last c e := by
  have a := enclosed h
  obtain ⟨x,y⟩ := p
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    simp [inside,Internal,band,dir,last,xPort,yPort,point,offset,
      low,high,rim,shift,stripe] at a out ⊢
    omega

theorem internal_inside (he : Internal e) (h : (route c e).Has p) : inside c p := by
  unfold inside
  apply Decidable.byContradiction
  exact fun out => (border h out).1 he

theorem has_cases (h : a.Has p) : a.End p ∨ a.Interior p := by
  obtain ⟨i,b,rfl⟩ := h
  by_cases eq : i = 0
  · exact Or.inl (Or.inl (by rw [eq]; rfl))
  by_cases eq' : i = a.len
  · exact Or.inl (Or.inr (by rw [eq']; rfl))
  exact Or.inr ⟨i,by omega,by omega,rfl⟩

theorem at_has_both (h : a.At p q) : a.Has p ∧ a.Has q := by
  obtain ⟨i,b,h⟩ := h
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨⟨i,by omega,u⟩,⟨i+1,b,v⟩⟩
  exact ⟨⟨i+1,b,v⟩,⟨i,by omega,u⟩⟩

theorem at_interior (h : a.At p q) (n : 2 ≤ a.len) :
    a.Interior p ∨ a.Interior q := by
  obtain ⟨i,b,h⟩ := h
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · by_cases t : i=0
    · exact Or.inr ⟨i+1,by omega,by omega,v⟩
    exact Or.inl ⟨i,by omega,b,u⟩
  by_cases t : i=0
  · exact Or.inl ⟨i+1,by omega,by omega,v⟩
  exact Or.inr ⟨i,by omega,b,u⟩

theorem meet (a : (route c e).Has p) (b : (route c f).Has p) (n : e ≠ f) :
    (route c e).End p ∧ (route c f).End p := by
  rcases has_cases a with ha | ha
  · rcases has_cases b with hb | hb
    · exact ⟨ha,hb⟩
    exact False.elim (n (isolate hb a).symm)
  exact False.elim (n (isolate ha b))

theorem owner (a : (route c e).At p q) (b : (route c f).At p q) : e = f := by
  obtain ⟨u,v⟩ := at_has_both b
  exact (at_interior a (nice c e).length).elim (fun h => isolate h u) (fun h => isolate h v)

end RibbonLayout.Core
#print axioms RibbonLayout.Core.border
#print axioms RibbonLayout.Core.owner

