-- SPDX-License-Identifier: MIT
import LoopThreeCycle

/-!
同一行带中只有三个标签可能变化。其两个端点置换的逐标签混合
若仍是置换，就沿相等像传递两次，三个标签全部采用同一个端点。
-/
namespace LoopLock.ThreeWay
namespace Spec
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board} {u v w : I → Bool}
    {p : Cell} {i j : I} {s t : Slot}

theorem row_case (h : Spec n rows cols ρ c x) (i : I) (u v w : I → Bool) (d : Int) :
    (∃ s, lane n (x w) (ρ i) d=label n ρ c x i s) ∨
      puzzle n rows (x u) (lane n (x w) (ρ i) d)=puzzle n rows (x v) (lane n (x w) (ρ i) d) := by
  have col := Int.emod_eq_of_lt (h.places i).1 (h.places i).2
  by_cases split : d%n=c i
  · left
    rw [h.cycle_point w (ρ i) (split.trans col.symm)]
    cases e : w i
    · exact ⟨.b,(h.lane_inj w (off I) (h.owned i) _).mpr (congrFun (h.localBit i w (off I) e) _)⟩
    exact ⟨.d,(h.lane_inj w (on I) (h.owned i) _).mpr (congrFun (h.localBit i w (on I) e) _)⟩
  by_cases toSplit : (d+1)%n=c i
  · have e := add_congr (toSplit.trans col.symm) (-1)
    rw [show d+1 + -1=d by omega,show c i + -1=c i-1 by omega] at e
    left
    rw [h.cycle_point w (ρ i) e]
    exact ⟨.a,h.before i _ _⟩
  right
  rw [h.away i w u split,h.advance u (h.owned i),h.away i u v split,h.advance v (h.owned i)]
  exact h.away i u v toSplit

theorem follow (h : Spec n rows cols ρ c x) (i : I) (ne : u i≠v i)
    (m : Both n (puzzle n rows (x u)) (puzzle n rows (x v)) A)
    (seed : A (lane n (x u) (ρ i) (c i-1)) =
      puzzle n rows (x u) (lane n (x u) (ρ i) (c i-1))) (w : I → Bool) (d : Int) :
    A (lane n (x w) (ρ i) d)=puzzle n rows (x u) (lane n (x w) (ρ i) d) := by
  have r := h.owned i
  have diff := h.different i u v ne
  have one := m.pass (h.inner u _ _) (h.inner u _ _)
    ((h.first i u).trans (h.idle u v r diff).symm) seed
  have two := m.pass (h.inner u _ _) (h.inner v _ _)
    ((h.advance u r _).trans ((h.after i u v).trans (h.advance v r _).symm)) one
  have pair (t : I → Bool) :
      A (lane n (x t) (ρ i) (c i))=puzzle n rows (x u) (lane n (x t) (ρ i) (c i)) := by
    by_cases e : t i=u i
    · rw [(h.lane_inj t u r _).mpr (congrFun (h.localBit i t u e) _)]
      exact one
    have alt : t i=v i := by
      cases a : t i <;> cases b : u i <;> cases c : v i <;> simp_all
    rw [(h.lane_inj t v r _).mpr (congrFun (h.localBit i t v alt) _)]
    exact two
  rcases h.row_case i u v w d with ⟨s,e⟩|eq
  · rw [e]
    cases s
    · rw [label,h.before i (off I) u]
      exact seed
    · exact pair (off I)
    exact pair (on I)
  exact (m.2 _ (h.inner w _ _)).elim id (fun b => b.trans eq.symm)

#print axioms row_case
#print axioms follow

end Spec
end LoopLock.ThreeWay
