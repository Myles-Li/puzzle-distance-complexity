-- SPDX-License-Identifier: MIT
import LoopChoiceChain

/-!
从每一行带的公共前驱读出一个布尔位。五点传播定理把该位
扩到整带。再按活动格、固定带及带外三种情形合成全盘。
-/
namespace LoopLock.Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {A B P Q : Board} {p : Cell}

def readBit (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (A : Board) (i : I) : Bool :=
  if A (lane n (x (off I)) (ρ i) (c i-1))=lane n (x (off I)) (ρ i) (c i)
  then false else true

def Covered (n : Int) (rows : List Int) (x : (I → Bool) → Int → Int → Int) (p : Cell) :=
  ∃ w r, r∈rows ∧ p=lane n (x w) r p.2

theorem Both.replace (m : Both n P Q A) (eq : Agrees n B A) : Both n P Q B := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    rw [eq z hz]
    exact m.1.valid z hz
  · intro z t hz ht same
    rw [eq z hz,eq t ht] at same
    exact m.1.inj z t hz ht same
  · intro z hz
    obtain ⟨t,ht,e⟩ := m.1.surj z hz
    exact ⟨t,ht,(eq _ ht).trans e⟩
  intro z hz
  rw [eq z hz]
  exact m.2 z hz

namespace Spec

theorem chosen (h : Spec n rows cols ρ c x)
    (m : Both n (puzzle n rows (x (off I))) (puzzle n rows (x (on I))) A)
    (i : I) (w : I → Bool) (d : Int) :
    A (lane n (x w) (ρ i) d)=puzzle n rows (x (readBit n ρ c x A)) (lane n (x w) (ρ i) d) := by
  by_cases seed : A (lane n (x (off I)) (ρ i) (c i-1))=lane n (x (off I)) (ρ i) (c i)
  · have first := seed.trans (h.first i (off I)).symm
    have z := h.follow i (show off I i≠on I i by simp [off,on]) m first w d
    have eq : off I i=readBit n ρ c x A i := by rw [readBit,if_pos seed]; rfl
    exact z.trans (h.same_row _ _ w (h.owned i) (h.localBit i _ _ eq) d)
  have start := (m.2 _ (h.inner (off I) (ρ i) (c i-1))).resolve_left
    (fun g => seed (g.trans (h.first i _)))
  rw [h.before i (off I) (on I)] at start
  have z := h.follow i (show on I i≠off I i by simp [off,on]) m.symm start w d
  have eq : on I i=readBit n ρ c x A i := by rw [readBit,if_neg seed]; rfl
  exact z.trans (h.same_row _ _ w (h.owned i) (h.localBit i _ _ eq) d)

theorem outside (hp : inside n p) (miss : ¬Covered n rows x p) (w : I → Bool) :
    puzzle n rows (x w) p=p := by
  have block (r : Int) (hr : r∈rows) : p.1%n ≠ (r-x w r p.2)%n := by
    intro same
    have eq : canon n p=lane n (x w) r p.2 := canon_same.mpr ⟨same,rfl⟩
    exact miss ⟨w,r,hr,(canon_eq hp).symm.trans eq⟩
  exact (target_fixed block).trans (canon_eq hp)

#print axioms chosen

end Spec

namespace Spec

theorem read_agrees (h : Spec n rows cols ρ c x)
    (m : Both n (puzzle n rows (x (off I))) (puzzle n rows (x (on I))) A) :
    Agrees n A (puzzle n rows (x (readBit n ρ c x A))) := by
  intro p hp
  by_cases act : Covered n rows x p
  · obtain ⟨w,r,hr,eq⟩ := act
    by_cases owner : ∃ i, ρ i=r
    · obtain ⟨i,rfl⟩ := owner
      rw [eq]
      exact h.chosen m i w _
    have fixed := h.fixed r hr (fun i hit => owner ⟨i,hit⟩)
    rcases m.2 p hp with a|a
    · rw [a,eq]
      exact h.same_row _ _ w hr (fixed _ _) _
    rw [a,eq]
    exact h.same_row _ _ w hr (fixed _ _) _
  rcases m.2 p hp with a|a <;> rw [a,outside hp act,outside hp act]

theorem admissible (h : Spec n rows cols ρ c x) (u : I → Bool) :
    Both n (puzzle n rows (x (off I))) (puzzle n rows (x (on I))) (puzzle n rows (x u)) := by
  refine ⟨h.perm u,?_⟩
  intro p hp
  by_cases act : Covered n rows x p
  · obtain ⟨w,r,hr,eq⟩ := act
    rw [eq]
    by_cases owner : ∃ i, ρ i=r
    · obtain ⟨i,rfl⟩ := owner
      cases e : u i
      · exact .inl (h.same_row _ _ w hr (h.localBit i u (off I) e) _)
      exact .inr (h.same_row _ _ w hr (h.localBit i u (on I) e) _)
    exact .inl (h.same_row _ _ w hr (h.fixed r hr (fun i hit => owner ⟨i,hit⟩) _ _) _)
  left
  rw [outside hp act,outside hp act]

theorem full (h : Spec n rows cols ρ c x) : Full n rows x := by
  intro A
  exact ⟨fun m => ⟨_,h.read_agrees m⟩,fun ⟨w,e⟩ => (h.admissible w).replace e⟩

theorem read_exact (h : Spec n rows cols ρ c x) (w : I → Bool) :
    readBit n ρ c x (puzzle n rows (x w))=w :=
  (h.identifies _ _ (h.read_agrees (h.admissible w))).symm

#print axioms read_agrees
#print axioms admissible
#print axioms full
#print axioms read_exact

end Spec

end LoopLock.Choice
