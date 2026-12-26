-- SPDX-License-Identifier: MIT
-- 交口平移、四臂、端口附近的非交口性，以及整体 Valid。
import TileArm
namespace Tiles.Map
open TileCharge Coarse
open Upper.Forge

variable {a : Map} {m : Int} {P v w i j : Nat} {Q : Bool → Nat}
  {b p q y : Cell} {u : Port} {g : Junction.Net}

theorem Verified.hub_local (h : a.Verified m P Q) (r : a.real v) :
    Local (a.hub v).pos := indoor_local (h.inside _ r).2.1

theorem Verified.positive (h : a.Verified m P Q) (r : a.real v) :
    0<(a.fork v).pos.1 ∧ 0<(a.fork v).pos.2 := by
  obtain ⟨e,t,_⟩ := h.inside v r
  unfold InRange at e
  unfold Indoor at t
  simp only [fork,origin]; omega

theorem Verified.off (h : a.Verified m P Q) (r : a.real v) :
    (a.fork v).pos≠source ∧ (a.fork v).pos≠elbow := by
  constructor
  · intro s
    have pos := (h.positive r).1
    rw [s] at pos
    exact (by decide : ¬(0:Int)<0) pos
  intro e
  obtain ⟨u,t⟩ := zero_inv (h.hub_local r) elbow_local e
  exact (h.inside _ r).2.2 u t

theorem Verified.hub_unique (h : a.Verified m P Q) (r : a.real v) (t : a.real w)
    (e : (a.fork v).pos=(a.fork w).pos) : v=w := by
  obtain ⟨u,z⟩ := origin_inj (h.hub_local r) (h.hub_local t) e
  exact h.unique v w r t u z

theorem Verified.hub_pin (h : a.Verified m P Q) (r : a.real v) :
    (a.fork v).pin y j ↔ (a.drawing P).At (a.fork v).pos y j := by
  constructor
  · intro pin
    obtain ⟨p,rfl,k⟩ := local_pin (t:=a.hub v) (b:=a.box v) pin
    obtain ⟨i,t,e⟩ := (h.pin v r _ _).mp k
    exact translated t e
  intro atHub
  obtain ⟨s,e⟩ := h.off r
  obtain ⟨i,t,name⟩ := h.from_local (h.hub_local r) (h.away atHub s e)
  rcases t with ⟨p,link,rfl⟩|⟨u,_,eq,_⟩
  · exact translated_pin.mpr ((h.pin v r _ _).mpr ⟨i,link,name⟩)
  exact False.elim ((port_at u).2.1 (eq ▸ (h.inside _ r).2.1))

theorem Verified.actual (h : a.Verified m P Q) : Actual (a.drawing P) :=
  fun _ r _ _ p => (h.hub_pin r).mp p

theorem Verified.free (h : a.Verified m P Q) (lp : Local p) (f : a.Free b p) :
    Through (a.drawing P) (origin b p) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    obtain ⟨s,k⟩ := zero_inv lp source_local e
    exact (f.2 s).1 k
  · intro e
    obtain ⟨s,k⟩ := zero_inv lp elbow_local e
    exact (f.2 s).2 k
  rintro ⟨v,r,t⟩
  obtain ⟨x,y⟩ := origin_inj (h.hub_local r) lp t
  exact f.1 ⟨v,r,x,y⟩

theorem Verified.port_free (h : a.Verified m P Q) (b : Cell) (u : Port) :
    Through (a.drawing P) (origin b u.foot) := by
  apply h.free (port_at u).1
  refine ⟨?_,fun _ => (port_at u).2.2⟩
  rintro ⟨v,r,_,e⟩
  exact (port_at u).2.1 (e ▸ (h.inside _ r).2.1)

-- 需要的组合信息只涉及图的管号及片上未平移的四个臂号。
structure Graph (a : Map) (P : Nat) (Q : Bool → Nat) (g : Junction.Net) : Prop where
  ids : ∀ v, a.real v → Junction.distinct (a.hub v).ids
  degree : ∀ v, a.real v ↔ (g.legs v).length=4
  distinct : ∀ v, a.real v → Junction.distinct (g.legs v)
  list : ∀ v, a.real v → ∀ j, j ∈ g.legs v ↔ j ∈ (a.hub v).ids
  identify : ∀ v w, a.real v → g.legs v = g.legs w → v=w
  free : ∀ v, a.real v → g.weight v = 0
  joint : ∀ v, a.real v → ∀ i, Q i ∈ g.legs v → P ∈ g.legs v

theorem Verified.valid (h : a.Verified m P Q) (net : a.Graph P Q g) :
    Valid (a.drawing P) P Q g := by
  refine ⟨?_,fun _ _ _ _ w t => h.global_owner w t,
    fun _ _ _ _ _ w t ne => h.global_meet w t ne,?_,
    fun _ r _ _ atHub => (h.hub_pin r).mpr atHub,fun _ _ r t => h.hub_unique r t,
    fun _ r => h.off r,net.ids,fun v => (net.degree v).mp,net.distinct,net.list,
    net.identify,net.free,net.joint⟩
  · intro x y j atEdge
    rcases h.cases_at atEdge with w|u|u
    · exact Or.inl (h.ordinary w)
    · exact Or.inr (Or.inl ⟨u.1,u.2.1⟩)
    exact Or.inr (Or.inr ⟨u.1,u.2.1⟩)
  intro y j atRoot
  rcases h.cases_at atRoot with w|u|u
  · exact Or.inr (h.source_tip w)
  · exact Or.inl u.2
  exact False.elim ((by decide : source ≠ elbow) u.2.1)

#print axioms Verified.valid
#print axioms Verified.actual
#print axioms Verified.port_free
end Tiles.Map

