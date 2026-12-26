-- SPDX-License-Identifier: MIT
-- 等长也不许从两个方向分别深入。预算余量只能容许在较贵的邻格做一次原路折返。
import TileToll
namespace TileNet.Plateau
open Physical TileCharge
variable {n : Nat} {β : Pos n} {A : Board n} {u : List (Pos n)}
    {d : RootPlan} {s vis : List Cell} {a : Zone} {zs os ss r : Zones}
    {f : Bool → List Cell} {vs : List Nat}

theorem near_free (st : RootStatic d β A) (p : Cell) (dist : MD corner0 p ≤ 2) :
    d.tube p=none := by
  cases e : d.tube p with
  | none => rfl
  | some j =>
    have low := st.from_origin (st.corner p j e (by omega)) e
    have h := d.large
    unfold MD at *
    omega

theorem wide_inside (st : RootStatic d β A) (foot : Footprint d vis s)
    (g : Groups d s a zs os [] ss) (hit : Wide vis) : Wide a.sites := by
  have enter (p q : Cell) (hp : p∈a.sites) (hq : q∈vis) (low : MD corner0 q≤2)
      (edge : Adj p q) : q∈a.sites :=
    g.div.closed a (by simp) p hp q ((foot.spec q).mpr ⟨hq,near_free st _ low⟩) edge
  have l : (1,0)∈a.sites := enter _ _ g.first hit.1 (by decide) (by unfold Adj; decide)
  have k : (0,1)∈a.sites := enter _ _ g.first hit.2.1 (by decide) (by unfold Adj; decide)
  refine ⟨l,k,?_⟩
  rcases hit.2.2 with m|m
  · exact .inl (enter _ _ k m (by decide) (by unfold Adj; decide))
  exact .inr (enter _ _ k m (by decide) (by unfold Adj; decide))

theorem excess (h : Walk β A β u id β) (st : RootStatic d β A)
    (foot : Footprint d ((β::u).map emb) s) (g : Groups d s a zs os [] ss)
    (choice : Recovery d a os false vs) (acc : Accounts d ss f r)
    (hit : Wide a.sites) (ok : u.length≤d.reference) : False := by
  have spent := h.split_bill st foot g acc false
  have fixed := choice.fixed
  have other := h.large_tip st foot g acc (g.unselected st choice.choice)
  obtain ⟨body,wrong⟩ := h.body_charge st foot g choice acc
  have cost : d.reference≤d.cost false vs+2 := by
    simp only [RootPlan.reference,RootPlan.cost,RootPlan.tip,Bool.false_eq_true,if_false]
    omega
  rw [RootPlan.expanded] at cost
  obtain ⟨⟨x,y⟩,deep,sx,sy⟩ := g.trunk st choice.choice
  simp only at sx sy
  have depth : 1000≤d.depth := by unfold RootPlan.depth; have t := d.large; omega
  obtain ⟨span,axis⟩ := toll g.root_conn g.first hit deep (by omega) (by omega)
  by_cases attached : Attaches d a false
  · obtain ⟨p,hp,q,hq,e⟩ := attached
    have close := (st.caps false).limit hq e
    change (d.tip false:Int)-1≤p.1 at close
    have bound := span p hp
    obtain ⟨low,star⟩ := h.small_tip st foot g acc false
    have seen := star (by omega)
    have tip := d.tip_lo false
    have more := axis ((d.tip false:Int)-1) (by have large := d.large; omega) seen
    omega
  have cap := h.large_tip st foot g acc attached
  by_cases small : Squeezed d a false
  · obtain ⟨p,hp,t⟩ := g.side st choice.choice
    change (d.tip false:Int)≤p.1+3 at t
    have bound := span p hp
    have extra := wrong small
    omega
  apply small
  intro p hp
  have bound := span p hp
  change p.1≤(d.tip false:Int)-3
  omega

theorem not_wide (h : Walk β A β u id β) (st : RootStatic d β A)
    (bias : d.bias=1) (ok : u.length≤d.reference) : ¬Wide ((β::u).map emb) := by
  intro hit
  obtain ⟨s,a,zs,os,ss,i,vs,foot,g,choice⟩ :=
    h.recovery st (Nat.le_trans ok d.reference_ok)
  obtain ⟨f,r,acc⟩ := g.allocate st
  cases i with
  | false => exact excess h st foot g choice acc (wide_inside st foot g hit) ok
  | true =>
    obtain ⟨low,avoid⟩ := h.root_estimate st foot g choice acc
    have lower : d.reference≤d.cost true vs := by
      simp only [RootPlan.reference,RootPlan.cost,RootPlan.tip,bias,if_true]
      omega
    exact avoid (by omega) hit.1

#print axioms not_wide
end TileNet.Plateau


