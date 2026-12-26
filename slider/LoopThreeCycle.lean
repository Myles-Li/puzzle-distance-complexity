-- SPDX-License-Identifier: MIT
import LoopThreeShift

/-!
精确三循环。每位三个不同标签占三个不同座位，另一个取值
将它们循环一格。不同变量的三元组在标签和座位两个方向都不相交。
-/
namespace LoopLock.ThreeWay
namespace Spec
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board} {u v w : I → Bool}
    {p : Cell} {i j : I} {s t : Slot}

theorem label_inside (h : Spec n rows cols ρ c x) (i : I) (s : Slot) :
    inside n (label n ρ c x i s) := by
  obtain ⟨u,d,eq⟩ := label_lane n ρ c x i s
  rw [eq]
  exact h.inner _ _ _

theorem label_inj (h : Spec n rows cols ρ c x)
    (eq : label n ρ c x i s=label n ρ c x j t) : i=j ∧ s=t := by
  have same : i=j := by
    obtain ⟨u,d,e⟩ := label_lane n ρ c x i s
    obtain ⟨v,f,g⟩ := label_lane n ρ c x j t
    have z := e.symm.trans (eq.trans g)
    have col : d%n=f%n := congrArg Prod.snd z
    rw [←h.cycle_point v (ρ j) col] at z
    apply h.unique
    exact Classical.byContradiction fun ne =>
      h.cross u v (h.owned i) (h.owned j) ne d (congrArg Prod.fst z)
  subst j
  have ab : label n ρ c x i .a≠label n ρ c x i .b :=
    fun e => Choice.short_gap (a:=c i-1) (b:=c i) h.large (by omega) (by omega) (congrArg Prod.snd e)
  have ad : label n ρ c x i .a≠label n ρ c x i .d :=
    fun e => Choice.short_gap (a:=c i-1) (b:=c i) h.large (by omega) (by omega) (congrArg Prod.snd e)
  have bd : label n ρ c x i .b≠label n ρ c x i .d :=
    fun e => h.different i (off I) (on I) (by simp [off,on]) ((h.lane_inj _ _ (h.owned i) _).mp e)
  refine ⟨rfl,?_⟩
  cases s <;> cases t
  · rfl
  · exact (ab eq).elim
  · exact (ad eq).elim
  · exact (ab eq.symm).elim
  · rfl
  · exact (bd eq).elim
  · exact (ad eq.symm).elim
  · exact (bd eq.symm).elim
  rfl

theorem maps_off (h : Spec n rows cols ρ c x) (i : I) (s : Slot) :
    puzzle n rows (x (off I)) (label n ρ c x i s)=seat n ρ c x i s := by
  cases s
  · exact h.first i (off I)
  · exact h.advance (off I) (h.owned i) (c i)
  exact h.idle (on I) (off I) (h.owned i) (h.different i _ _ (by simp [on,off]))

theorem maps_on (h : Spec n rows cols ρ c x) (i : I) (s : Slot) :
    puzzle n rows (x (on I)) (label n ρ c x i (spin s))=seat n ρ c x i s := by
  cases s
  · exact h.idle (off I) (on I) (h.owned i) (h.different i _ _ (by simp [on,off]))
  · exact (h.advance (on I) (h.owned i) (c i)).trans (h.after i _ _)
  exact (congrArg (puzzle n rows (x (on I))) (h.before i (off I) (on I))).trans (h.first i _)

theorem maps (h : Spec n rows cols ρ c x) (w : I → Bool) (i : I) (s : Slot) :
    puzzle n rows (x w) (label n ρ c x i (order (w i) s))=seat n ρ c x i s := by
  obtain ⟨u,d,e⟩ := label_lane n ρ c x i (order (w i) s)
  rw [e]
  cases a : w i
  · rw [h.same_row w (off I) u (h.owned i) (h.localBit i w (off I) a),←e,a]
    exact h.maps_off i s
  rw [h.same_row w (on I) u (h.owned i) (h.localBit i w (on I) a),←e,a]
  exact h.maps_on i s

theorem seat_inside (h : Spec n rows cols ρ c x) (i : I) (s : Slot) :
    inside n (seat n ρ c x i s) := by
  rw [←h.maps_off i s]
  exact (h.perm _).valid _ (h.label_inside i s)

theorem seat_inj (h : Spec n rows cols ρ c x)
    (eq : seat n ρ c x i s=seat n ρ c x j t) : i=j ∧ s=t := by
  rw [←h.maps_off i s,←h.maps_off j t] at eq
  exact h.label_inj ((h.perm _).inj _ _ (h.label_inside i s) (h.label_inside j t) eq)

theorem table_at (h : Spec n rows cols ρ c x) (u : Table n (puzzle n rows (x w)) U)
    (i : I) (s : Slot) : U (seat n ρ c x i s)=label n ρ c x i (order (w i) s) := by
  rw [←h.maps w i s]
  exact u.2 _ (h.label_inside i _)

#print axioms label_inj
#print axioms maps
#print axioms seat_inj
#print axioms table_at

end Spec
end LoopLock.ThreeWay
