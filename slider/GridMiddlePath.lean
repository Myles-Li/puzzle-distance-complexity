-- SPDX-License-Identifier: MIT
import GridMiddleStep

/-!
补全之间每次编辑恰改三格。编辑数与还原一个补全所用的滑步数分开记录。
以下路径的每个顶点都满足给定的最短还原预算。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {m q r d k L : Nat} {o : Offer} {A B C : Board o.n}

inductive Edits (o : Offer) (L : Nat) : Board o.n → Board o.n → Nat → Prop
  | start {A} (ok : o.fill A) (price : Within o.rule A L) : Edits o L A A 0
  | next {A B C k} (old : Edits o L A B k) (step : Nearby B C)
      (ok : o.fill C) (price : Within o.rule C L) : Edits o L A C (k+1)

theorem Edits.track (p : Edits o L A B k) : Offer.Track o L A B := by
  induction p with
  | start ok low => exact .start ok low
  | next _ step ok low ih => exact .next ih step ok low

theorem adjacent (f : Statement q (Fin r)) (hd : 1≤d) (u v : Code q d) :
    Nearby (plate f hd u) (plate f hd v) ↔ distance u v=1 :=
  adjacent_iff (machine f hd).gates u v

theorem lower (f : Statement q (Fin r)) (hd : 1≤d)
    {A B : Board (offer f hd).n} {L k : Nat} (p : Edits (offer f hd) L A B k) :
    ∀ u v, plate f hd u=A → plate f hd v=B → distance u v≤k := by
  have cube := (output f hd).2.2
  induction p with
  | start _ _ =>
    intro u v a b
    rw [cube.one u v (a.trans b.symm),ham_refl]
    exact Nat.le_refl _
  | @next B C k old step _ _ ih =>
    intro u v a b
    obtain ⟨w,e⟩ := cube.onto B old.track.end_ok.1
    have bound := ih u w a e
    rw [←e,←b] at step
    have cost := (adjacent f hd w v).mp step
    have tri := Valley.triangle u w v
    omega

theorem path (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (far : 2≤d)
    {u v : Code q d} (a : ¬Failed f hd u) (b : ¬Failed f hd v) :
    Edits (offer f hd) (offer f hd).K (plate f hd u) (plate f hd v) (distance u v) := by
  have cube := (output f hd).2.2
  rw [Valley.commute u v]
  generalize eq : distance v u=k
  induction k generalizing v with
  | zero =>
    rw [ham_zero.mp eq]
    exact .start (cube.ok _) ((price f hq hd _).1.mpr a).1
  | succ k ih =>
    have ne : v≠u := fun e => by rw [e,ham_refl] at eq; omega
    obtain ⟨t,edge,smaller,good⟩ := approach f hd far ne a
    rw [Valley.commute] at edge
    exact .next (ih good (by omega)) ((adjacent f hd t v).mpr edge)
      (cube.ok v) ((price f hq hd v).1.mpr b).1

theorem isometric (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (far : 2≤d)
    {A B : Board (offer f hd).n} (a : (offer f hd).fill A) (b : (offer f hd).fill B)
    (lowA : Exact (offer f hd).rule A (offer f hd).K)
    (lowB : Exact (offer f hd).rule B (offer f hd).K) :
    ∃ k, k≤width q d ∧ Number (fun i => A i≠B i) (3*k) ∧
      Edits (offer f hd) (offer f hd).K A B k ∧
      ∀ L j, Edits (offer f hd) L A B j → k≤j := by
  obtain ⟨u,rfl⟩ := (output f hd).2.2.onto A a
  obtain ⟨v,rfl⟩ := (output f hd).2.2.onto B b
  exact ⟨_,ham_upper u v,printed f hd u v,
    path f hq hd far ((price f hq hd _).1.mp lowA) ((price f hq hd _).1.mp lowB),
    fun _ _ p => lower f hd p u v rfl rfl⟩

#print axioms Edits.track
#print axioms lower
#print axioms path
#print axioms isometric

end Grid.Duo.Middle
