-- SPDX-License-Identifier: MIT
-- 上游图的四臂列表无重时，只要每个原图臂号能在局部交口找到一次。
import TileKit
namespace Tiles.Map
open TileCharge Coarse Junction

theorem length_of_within {u v : Tubes} (h : distinct u) (sub : within u v) :
    u.length ≤ v.length := by
  obtain ⟨_,s,e,_⟩ := removal (l:=v) h
  have emp : unvisited u v=[] := by
    cases eq : unvisited u v with
    | nil => rfl
    | cons x xs =>
      have t := (s x).mp (by rw [eq]; simp)
      exact False.elim (t.2 (sub x t.1))
  simpa [emp] using e

theorem full_list {u v : Tubes} (h : distinct u) (sub : within u v) (n : u.length=v.length) :
    distinct v ∧ within v u := by
  induction v generalizing u with
  | nil =>
    exact ⟨trivial,by intro x hx; cases hx⟩
  | cons x xs ih =>
    obtain ⟨d,t,e⟩ := drop_spec (x:=x) h
    have rest : within (dropId x u) xs := by
      intro y hy
      have q := (t y).mp hy
      exact (List.mem_cons.mp (sub y q.1)).resolve_left q.2
    have small := length_of_within d rest
    rw [List.length_cons] at n
    by_cases hit : x∈u
    · rw [if_pos hit] at e
      obtain ⟨g,r⟩ := ih d rest (by omega)
      refine ⟨⟨fun a => ((t x).mp (r _ a)).2 rfl,g⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq | k
      · subst y; exact hit
      exact ((t y).mp (r y k)).1
    rw [if_neg hit] at e; omega

theorem Graph.of_subset {a : Map} {g : Junction.Net} {P : Nat} {Q : Bool → Nat}
    (degree : ∀ v, a.real v ↔ (g.legs v).length=4)
    (uniq : ∀ v, a.real v → Junction.distinct (g.legs v))
    (covers : ∀ v, a.real v → within (g.legs v) (a.hub v).ids)
    (identify : ∀ v w, a.real v → g.legs v = g.legs w → v=w)
    (free : ∀ v, a.real v → g.weight v = 0)
    (joint : ∀ v, a.real v → ∀ i, Q i ∈ g.legs v → P ∈ g.legs v) : a.Graph P Q g := by
  have d (v) (r : a.real v) :=
    full_list (uniq v r) (covers v r) (show (g.legs v).length=(a.hub v).ids.length
      from (degree v).mp r)
  exact ⟨fun v r => (d v r).1,degree,uniq,fun v r j => ⟨covers v r j,(d v r).2 j⟩,
    identify,free,joint⟩

#print axioms Graph.of_subset
end Tiles.Map


