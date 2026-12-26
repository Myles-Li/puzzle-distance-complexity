-- SPDX-License-Identifier: MIT
import GeoMotion
import GeoPair
/-!
中区取初始列 [120q,200q]，其任一牌总共向左至多 48q 格。
一块外区牌若能触及交换口，反推它的初始列也在该区，矛盾。
-/
namespace Geo
set_option maxHeartbeats 950000
variable {a Q X Y u w t U W s V Z l : Int} {f g i j b c : Flow} {q : Nat}
    {P : Int → Prop}

def Central (a : Int) (q : Nat) (t : Int) (v : XY) :=
  a≤v.1 ∧ v.1<a+4 ∧ 120*(q:Int)-t≤v.2 ∧ v.2≤200*(q:Int)

structure Compare (a : Int) (q : Nat) (u w t U W s : Int) (f i b : Flow) : Prop where
  middle : ∀ v, Central a q t v → f v=i v ∧ Central a q s (f v).pos
  edge : ∀ x v, ¬Central a q 0 x → Live (a+4) u w t x v → f v=b v
  update : Advance (a+4) u w t U W s b

theorem Compare.join (left : Compare a q u w t U W s f i b)
    (right : Compare a q U W s V Z l g j c) :
    Compare a q u w t V Z l (compose f g) (compose i j) (compose b c) := by
  constructor
  · intro v h
    obtain ⟨e,k⟩ := left.middle v h
    obtain ⟨p,m⟩ := right.middle _ k
    refine ⟨?_,m⟩
    simp only [compose,←e,p]
  · intro x v h live
    have k := (left.update x v live).2
    simp only [compose,left.edge x v h live,right.edge _ _ h k]
  · exact left.update.join right.update

theorem equal_compare (a : Int) (q : Nat) (u w t : Int) :
    Compare a q u w t u w t unit unit unit :=
  ⟨fun _ h => ⟨rfl,h⟩,fun _ _ _ _ => rfl,fun _ _ h => ⟨rfl,h⟩⟩

structure Margin (q : Nat) (u w t : Int) : Prop where
  two : 2≤q
  left : u ≤ 54*(q:Int)
  right : 206*(q:Int) ≤ w
  clock : t ≤ 48*(q:Int)

def Regular (q : Nat) (P : Int → Prop) :=
  Gaps P ∧ ∀ d, P d → 124*(q:Int)≤d ∧ d≤148*(q:Int)

theorem Regular.place (h : Regular q P) (m : Margin q u w t) : range u w P := by
  intro d hd
  have := h.2 d hd
  cases m; omega

theorem central_step (lo : a≤X) (hi : X<a+4) (l : a≤Y) (r : Y<a+4)
    (v : XY) (h : Central a q t v) :
    Central a q (t+2) (exchange X Y P v).pos := by
  simp only [exchange,Central]
  unfold Central at h
  repeat' first | omega | (split <;> try simp only)

theorem compare_pair (m : Margin q u w t) (good : Regular q P)
    (lo : a≤X) (hi : X<a+4) (l : a≤Y) (r : Y<a+4) (ne : X≠Y) :
    Compare a q u w t (u+2) (w-2) (t+2) (pair X Y (a+4) u w P)
      (exchange X Y P) (plainPair X (a+4) u w) := by
  have gap := good.place m
  cases m
  constructor
  · intro v z
    have h := z
    unfold Central at h
    have e := pair_mid hi r ne good.1 v (by omega) (u:=u) (w:=w) (by omega) (by omega)
    rw [e]
    exact ⟨rfl,central_step lo hi l r v z⟩
  · intro x v z live
    by_cases act : v.1=X ∨ v.1=Y
    · apply pair_far hi r (by omega) gap
      intro d hd
      have b := good.2 d hd
      by_cases far : v.2<d-4 ∨ d+4<v.2
      · exact far
      have h := live (by omega) (by omega)
      exfalso; apply z
      unfold Central; omega
    · exact pair_other hi r (by omega) gap v (by omega) (by omega)
  exact plainPair_advance hi (by omega)

theorem compare_jump (m : Margin q u w t) (r : X<a+4) :
    Compare a q u w t (u+1) w t (jump X Y u) unit (jump X Y u) := by
  cases m
  refine ⟨?_,fun _ _ _ _ => rfl,jump_advance (by omega) r⟩
  intro v h
  have := h
  unfold Central at this
  rw [jump_off (by omega)]
  exact ⟨rfl,h⟩

theorem compare_drop (m : Margin q u w t) :
    Compare a q u w t (u+1) w t (drop X Y u) unit (drop X Y u) := by
  cases m
  refine ⟨?_,fun _ _ _ _ => rfl,drop_advance (by omega)⟩
  intro v h
  have := h
  unfold Central at this
  rw [drop_off (by omega)]
  exact ⟨rfl,h⟩
end Geo
