-- SPDX-License-Identifier: MIT
-- 合并普通滑块长度上界。允许初盘不可达，按不存在两个不同分量处理。
import TileReadGraph
import RunFinite
namespace TileNet.Ends
open SwitchCost Physical TileCharge PuzzleLogic Separation Tie
variable {n : Nat} {β : Pos n} {A : Board n} {w : List (Pos n)}

theorem all_boards (c : Corner β) (b : A β=β)
    (dist : Nat → Bool) (ask : Bool → Nat → Bool)
    (length : ∀ k, dist k=true ↔ ∃ x, Pass β (Sync.limit n) A k x=true)
    (pair : ∀ j k, ask j k=true ↔ ∃ x y, check β (Sync.limit n) A j k x y=true) :
    ((read (Sync.limit n) dist ask).1=true ↔ Disconnected β A) ∧
    (read (Sync.limit n) dist ask).2≤(Sync.limit n).log2+4 ∧
    Sync.limit n ≤ 2^64*(n+1)^3 := by
  have h := read_spec c b (Sync.all_caps β).1 dist ask length pair
  exact ⟨h.1,h.2,Sync.polynomial n⟩

theorem promised (c : Corner β) (b : A β=β) (best : Optimal (ordinary β) A w)
    (promise : ∀ u, Optimal (ordinary β) A u → ¬Mixed β w u) :
    Disconnected β A ↔ Positive β A w := by
  rw [←either_end c b best]
  constructor
  · intro h
    exact (criterion.mp ⟨c,b,best,h⟩).1
  intro yes
  suffices t : ¬ Negative β A w from (criterion.mpr ⟨yes,t⟩).2.2.2
  rintro ⟨u,ok,z|⟨eq,mix⟩⟩
  · exact Nat.not_lt_of_le (best.2.2 _ ok) z
  exact promise _ (inherits best ok eq) mix

theorem connected_cost (c : Corner β) (b : A β=β) (best : Optimal (ordinary β) A w)
    {u} (opt : Optimal (ordinary β) A u) :
    Connected β A w u ↔ w=u ∨ Edge β w u ∨
       ∃ v, Optimal (ordinary β) A v ∧ Edge β w v ∧ Edge β v u := by
  constructor
  · intro h
    by_cases eq : w=u
    · exact .inl eq
    have l := nonempty (length_eq opt best) eq
    by_cases e : Edge β w u
    · exact .inr (.inl e)
    have d : Opposite β w u :=
      ⟨fun m => e ((contacts c b best opt l).mpr (.inl m)),
       fun m => e ((contacts c b best opt l).mpr (.inr m))⟩
    have t := ((connected_iff c b l best opt).mp h).resolve_left e
    exact .inr (.inr (distance_two c b l best opt d t))
  rintro (eq|e|⟨v,h,i,j⟩)
  · subst u
    exact .base best
  · exact .next (.base best) opt e
  exact .next (.next (.base best) h i) opt j

theorem along {i : Bool} {B : Board n} (c : Corner β) (wlk : Walk β A β w B β)
    (long : 2≤w.length) (has : Side β w i) : front β w=i := by
  obtain ⟨p,a,e,t⟩ := Tie.first wlk c long has
  subst w
  exact primary_same (key_step c (Plateau.first_edge wlk) a) t

theorem constant_side {H : Prop} (d : Primary β A w H) :
    ∀ v, Optimal (ordinary β) A v → front β v=back β v := by
  intro v best
  obtain ⟨i,side,_⟩ := d.split v best
  have wlk := (move_iff d.blank _).mp best.1
  obtain ⟨u,back',eq,_⟩ := wlk.reverse
  have len := d.long best
  have len' := congrArg List.length eq
  simp only [List.length_cons,List.length_reverse] at len'
  rw [along d.corner wlk len side,back,←eq]
  exact (along d.corner back' (by omega) (reverse_side eq side)).symm

theorem promised_case {H : Prop} (d : Primary β A w H) :
    (∀ v, Optimal (ordinary β) A v → ¬Mixed β w v) ∧ (Positive β A w ↔ H) := by
  have const := constant_side d
  have h : ∀ v, Optimal (ordinary β) A v → ¬Mixed β w v := by
    intro v best
    exact cut.mpr ⟨fun _ => const v best,fun _ => const w d.best⟩
  exact ⟨h,(promised d.corner d.blank d.best h).symm.trans d.pieces⟩

#print axioms promised_case
#print axioms all_boards
#print axioms promised
#print axioms connected_cost
end TileNet.Ends



