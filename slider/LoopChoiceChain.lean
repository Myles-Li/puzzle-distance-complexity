-- SPDX-License-Identifier: MIT
import LoopChoicePair

/-!
两表在相邻两列给出四个中间点。若第一条边已选，沿标签全异条件
推进四次，其余四条也必须跟随。相对置换的五点之外两表相同。
-/
namespace LoopLock.Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {P Q A : Board} {p q : Cell}

theorem Both.symm (m : Both n P Q A) : Both n Q P A :=
  ⟨m.1,fun z hz => (m.2 z hz).symm⟩

theorem Both.pass (m : Both n P Q A) (a : inside n p) (b : inside n q)
    (edge : P p=Q q) (first : A p=P p) : A q=P q := by
  rcases m.2 q b with right | wrong
  · exact right
  have eq := m.1.inj p q a b (first.trans (edge.trans wrong.symm))
  subst q
  exact first

namespace Spec
variable {u v : I → Bool}

/-- 在环的两条分支上，不论标签属于哪条分支，都要取首边指定的值。 -/
theorem four (h : Spec n rows cols ρ c x) (i : I) (ne : u i≠v i)
    (m : Both n (puzzle n rows (x u)) (puzzle n rows (x v)) A)
    (seed : A (lane n (x u) (ρ i) (c i-1)) =
      puzzle n rows (x u) (lane n (x u) (ρ i) (c i-1))) :
    ∀ w : I → Bool, ∀ d, d=c i ∨ d=c i+1 →
      A (lane n (x w) (ρ i) d)=puzzle n rows (x u) (lane n (x w) (ρ i) d) := by
  have r := h.owned i
  have diff := h.different i u v ne (d:=c i) (.inl rfl)
  have next := h.different i u v ne (d:=c i+1) (.inr rfl)
  have one := m.pass (h.inner u _ _) (h.inner u _ _)
    ((h.first i u).trans (h.idle u v r diff).symm) seed
  have two := m.pass (h.inner u _ _) (h.inner u _ _)
    ((h.advance u r _).trans (h.idle u v r next).symm) one
  have three := m.pass (h.inner u _ _) (h.inner v _ _)
    ((h.advance u r _).trans ((h.after i u v).trans (h.advance v r _).symm)) two
  have last := m.pass (h.inner v _ _) (h.inner v _ _)
    ((h.idle v u r (Ne.symm next)).trans (h.advance v r _).symm) three
  intro w d atPair
  by_cases eq : w i=u i
  · rw [(h.lane_inj w u r d).mpr (congrFun (h.localBit i w u eq) d)]
    rcases atPair with e | e
    · subst d; exact one
    subst d; exact two
  have alt : w i=v i := by
    cases a : w i <;> cases b : u i <;> cases c : v i <;> simp_all
  rw [(h.lane_inj w v r d).mpr (congrFun (h.localBit i w v alt) d)]
  rcases atPair with e | e
  · subst d; exact last
  subst d; exact three

#print axioms four

theorem follow (h : Spec n rows cols ρ c x) (i : I) (ne : u i≠v i)
    (m : Both n (puzzle n rows (x u)) (puzzle n rows (x v)) A)
    (seed : A (lane n (x u) (ρ i) (c i-1)) =
      puzzle n rows (x u) (lane n (x u) (ρ i) (c i-1))) (w : I → Bool) (d : Int) :
    A (lane n (x w) (ρ i) d)=puzzle n rows (x u) (lane n (x w) (ρ i) d) := by
  have lo := h.places i
  have upper : (c i+1)%n=c i+1 := Int.emod_eq_of_lt (by omega) (by omega)
  have lower : c i%n=c i := Int.emod_eq_of_lt lo.1 (by omega)
  by_cases atL : d%n=c i
  · rw [h.cycle_point w (ρ i) (atL.trans lower.symm)]
    exact h.four i ne m seed w _ (.inl rfl)
  by_cases atR : d%n=c i+1
  · rw [h.cycle_point w (ρ i) (atR.trans upper.symm)]
    exact h.four i ne m seed w _ (.inr rfl)
  rw [h.away i w u atL atR]
  by_cases atRoot : (d+1)%n=c i
  · have e := add_congr (atRoot.trans lower.symm) (-1)
    rw [show d+1 + -1=d by omega,show c i + -1=c i-1 by omega] at e
    rw [h.cycle_point u (ρ i) e]
    exact seed
  have away : (d+1)%n≠c i+1 := by
    intro bad
    have e := add_congr (bad.trans upper.symm) (-1)
    rw [show d+1 + -1=d by omega,show c i+1 + -1=c i by omega] at e
    exact atL (e.trans lower)
  rcases m.2 _ (h.inner u (ρ i) d) with useP | useQ
  · exact useP
  rw [useQ,h.advance u (h.owned i),h.away i u v atL atR,h.advance v (h.owned i)]
  exact h.away i v u atRoot away

#print axioms follow

end Spec

end LoopLock.Choice
