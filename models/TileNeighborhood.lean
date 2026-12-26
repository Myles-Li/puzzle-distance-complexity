-- SPDX-License-Identifier: MIT
-- 允许任意多次等长动作，甚至允许回升到原长度，只要每次新路线都在旧路线的开邻域内就不可能改进。
import TileCut
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β z : Pos n} {A : Board n} {w u v : List (Pos n)} {H : Prop} {L : Nat}

def Near (β : Pos n) (A : Board n) (D : Nat) (v u : List (Pos n)) :=
  ∀ p B, At β A u B p → ∃ q C x, At β A v C q ∧ Walk β B p x C q ∧ x.length<D

inductive Reach {T : Type} (s : T) (allow : T → Prop) (step : T → T → Prop) : T → Prop where
  | base : allow s → Reach s allow step s
  | next {v u} : Reach s allow step v → allow u → step v u → Reach s allow step u

theorem Reach.allowed {T : Type} {s u : T} {a : T → Prop} {r : T → T → Prop}
    (h : Reach s a r u) : a u := by
  cases h with
  | base ok => exact ok
  | next _ ok _ => exact ok

theorem Reach.invariant {T : Type} {s u : T} {a : T → Prop} {r : T → T → Prop}
    (h : Reach s a r u) (P : T → Prop) (init : P s)
    (closed : ∀ v u, a v → a u → r v u → P v → P u) : P u := by
  induction h with
  | base => exact init
  | next h ok step ih => exact closed _ _ h.allowed ok step ih

theorem Cut.all_same (c : Cut β A w H) {R : List (Pos n) → List (Pos n) → Prop}
    (holds : ∀ v u, Band β A w.length v → Band β A w.length u → R v u → Upper β v → Upper β u)
    (trail : Reach w (Band β A w.length) R u) : u.length=w.length :=
  c.expensive trail.allowed (trail.invariant _ c.reference holds)

theorem Cut.cross (c : Cut β A w H) (wrong : A z≠z) (far : 2≤radius β z)
    (band : Band β A w.length u) (cheap : ¬ Upper β u) :
    ∃ C, Mid β A u C z ∧ ∀ v, Upper β v → DistantFrom β A v C z (radius β z) := by
  obtain ⟨C,mid⟩ := mid_of_wrong ((move_iff c.spec.blank u).mp band.1) wrong
  obtain ⟨r,a⟩ := selected c.spec.side
  obtain ⟨t,b,_⟩ := find_side cheap
  have diff := (split_side c.spec.corner a b).2.2
  have off : z≠β := by intro e; subst z; simp [radius,MD] at far
  have ne : z≠r := by
    intro e
    subst z
    have d : radius β r=1 := by
      unfold radius
      rw [← turn_distance,home c.spec.corner,a]
      rfl
    omega
  have l := cheap_label c.spec.corner a b (c.thin _ band) cheap mid.at_path off ne
  refine ⟨C,mid,?_⟩
  intro v expensive p B hit x walk
  have mem : β∈z::x := by
    by_cases pos : p=β
    · rw [←pos]
      exact walk.last
    have k := costly_label c.spec.corner a expensive hit pos
    apply walk.changed
    rw [l,k]
    exact fun eq => diff (c.spec.legal.1 _ _ eq)
  have need := via walk β mem
  refine ⟨mem,?_⟩
  unfold radius MD
  unfold MD at need
  omega

theorem Cut.neighborhood (c : Cut β A w H) (wrong : A z≠z) (far : 2≤radius β z)
    (trail : Reach w (Band β A w.length) (Near β A (radius β z)) u) : u.length=w.length := by
  refine c.all_same ?_ trail
  intro v u _ band near expensive
  apply Classical.byContradiction
  intro cheap
  obtain ⟨C,m,dist⟩ := c.cross wrong far band cheap
  obtain ⟨q,B,x,hit,t,short⟩ := near _ _ m.at_path
  exact Nat.not_lt_of_le (dist v expensive _ _ hit x t).2 short

#print axioms Cut.cross
#print axioms Cut.neighborhood
end TileNet.Plateau

