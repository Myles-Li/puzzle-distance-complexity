/-
SPDX-License-Identifier: MIT
只须在起终点之间的最短路区间内严格低估。证明使用真实路径，
将其每一前缀重新接上原本的后缀，不要求估价一致。
-/
import GeoMiddle
open OptimalSearch
namespace Geo
set_option maxHeartbeats 1000000
variable {X : Type} {E : X → X → Prop} {s t x : X} {H : X → Nat}
    {L D g h : Nat}

def Along (E : X → X → Prop) (s t : X) (H : X → Nat) (L D : Nat) :=
  ∀ x g h, Walk E s g x → Walk E x h t → g+h=D → 0<h → H x<L*h

def Below (E : X → X → Prop) (t : X) (H : X → Nat) (L : Nat) :=
  H t=0 ∧ ∀ x h, Exact E x t h → 0<h → H x<L*h

theorem suffix (low : ∀ k, Walk E s k t → D≤k) (a : Walk E s g x) (b : Walk E x h t)
    (eq : g+h=D) : Exact E x t h := by
  refine ⟨b,?_⟩
  intro k alt
  have := low _ (a.join alt)
  omega

theorem Below.admissible (cap : Below E t H L) : Admissible E H L t := by
  intro v k w
  obtain ⟨d,opt⟩ := exists_exact w
  by_cases zero : d=0
  · subst d
    have p := opt.1
    cases p
    rw [cap.1]
    exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_of_lt (cap.2 v d opt (by omega)))
      (Nat.mul_le_mul_left L (opt.2 k w))

theorem Below.route (cap : Below E t H L) (opt : Exact E s t D) : Along E s t H L D :=
  fun _ _ _ first last eq => cap.2 _ _ (suffix opt.2 first last eq)

theorem Along.priced (cap : Along E s t H L D) (a : Walk E s g x) (b : Walk E x h t)
    (eq : g+h=D) (pos : 0<h) : L*g + H x < L*D := by
  have small := cap x g h a b eq pos
  rw [←eq,Nat.mul_add]
  omega

theorem Along.path (cap : Along E s t H L D) (a : Walk E s g x) (b : Walk E x h t)
    (eq : g+h=D) (pos : 0<h) : Strict E H L D s g x := by
  induction a generalizing h with
  | root =>
    apply Strict.root
    simpa only [Nat.mul_zero,Nat.zero_add] using cap.priced .root b eq pos
  | snoc pre e ih =>
    exact .snoc (ih (Walk.cons e b) (by omega) (by omega)) e
      (cap.priced (.snoc pre e) b eq pos)

def minusOne (L : Nat) (d : X → Nat) (x : X) := L*d x - 1

theorem minusOne_lip (d : X → Nat) (L : Nat) {u v : X} (h : d u≤d v+1) :
    minusOne L d u ≤ minusOne L d v + L := by
  have := Nat.mul_le_mul_left L h
  rw [Nat.mul_succ] at this
  unfold minusOne
  omega

theorem minusOne_error (d : X → Nat) (positive : 0<L) (pos : 0<d x) :
    minusOne L d x + 1 = L*d x := by
  have := Nat.mul_pos positive pos
  unfold minusOne
  omega


noncomputable def tight (E : X → X → Prop) (t : X) (L : Nat) :=
  minusOne L (Relative.distance E t)

theorem distance_value (opt : Exact E x t h) : Relative.distance E t x=h :=
  Nat.le_antisymm ((Relative.distance_exact opt.1).2 _ opt.1)
    (opt.2 _ (Relative.distance_exact opt.1).1)

theorem tight_error (positive : 0<L) (opt : Exact E x t h) (pos : 0<h) :
    tight E t L x + 1 = L*h := by
  have gain := Nat.mul_pos positive pos
  unfold tight minusOne
  rw [distance_value opt]
  omega

theorem tight_zero (E : X → X → Prop) (t : X) (L : Nat) : tight E t L t=0 := by
  have opt : Exact E t t 0 := ⟨.root,fun _ _ => Nat.zero_le _⟩
  unfold tight minusOne
  rw [distance_value opt]
  simp

theorem tight_below (E : X → X → Prop) (t : X) (positive : 0<L) :
    Below E t (tight E t L) L := by
  refine ⟨tight_zero E t L,?_⟩
  intro x d opt pos
  have := tight_error positive opt pos
  omega

theorem tight_consistent (reverse : ∀ ⦃u v⦄, E u v → E v u) (t : X) (L : Nat) :
    ∀ u v, E u v → tight E t L u ≤ tight E t L v+L := by
  intro u v edge
  have cmp := Relative.top_consistent reverse t 1 0 edge
  simp only [Relative.top,Nat.sub_zero,Nat.one_mul] at cmp
  exact minusOne_lip _ _ cmp

theorem tight_greatest (cap : Below E t H L) (sol : Walk E x h t) :
    H x≤tight E t L x := by
  obtain ⟨d,opt⟩ := exists_exact sol
  by_cases z : d=0
  · subst d
    have p := opt.1
    cases p
    rw [cap.1]
    exact Nat.zero_le _
  · have less := cap.2 _ _ opt (by omega)
    unfold tight minusOne
    rw [distance_value opt]
    omega

#print axioms Along.path
#print axioms tight_consistent
#print axioms tight_error
#print axioms tight_greatest
end Geo
