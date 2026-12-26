-- SPDX-License-Identifier: MIT
import LoopThree

/-!
任意两张赋值表的差异恰为变化位所带的互异三元组。
在每组三格上先读某端点，再用另一个端点反查座位，得到三循环。
-/
namespace LoopLock.ThreeWay
namespace Spec
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board} {u v w : I → Bool}
    {p : Cell} {i j : I} {s t : Slot}

theorem where_diff (h : Spec n rows cols ρ c x) (hp : inside n p)
    (e : puzzle n rows (x u) p≠puzzle n rows (x v) p) :
    ∃ i s, u i≠v i ∧ p=label n ρ c x i s := by
  by_cases act : Covered n rows x p
  · obtain ⟨w,r,hr,eq⟩ := act
    rw [eq] at e
    by_cases owner : ∃ i, ρ i=r
    · obtain ⟨i,rfl⟩ := owner
      have bit : u i≠v i :=
        fun b => e (h.same_row _ _ w hr (h.localBit i _ _ b) _)
      obtain ⟨s,g⟩ := (h.row_case i u v w p.2).resolve_right e
      exact ⟨i,s,bit,eq.trans g⟩
    have fixed := h.fixed r hr (fun i hit => owner ⟨i,hit⟩)
    exact (e (h.same_row _ _ w hr (fixed _ _) _)).elim
  exact (e ((outside hp act u).trans (outside hp act v).symm)).elim

theorem changes (h : Spec n rows cols ρ c x)
    (a : Table n (puzzle n rows (x u)) U) (b : Table n (puzzle n rows (x v)) V)
    (hp : inside n p) :
    U p≠V p ↔ ∃ i s, u i≠v i ∧ p=seat n ρ c x i s := by
  constructor
  · intro e
    have insideU := a.1.valid _ hp
    have name := (a.reverse (h.perm u)).2 _ hp
    have d : puzzle n rows (x u) (U p)≠puzzle n rows (x v) (U p) := by
      intro eq
      have pos := eq.symm.trans name
      exact (e ((b.eq_iff (h.perm v) insideU hp).mp pos).symm)
    obtain ⟨i,s,diff,l⟩ := h.where_diff insideU d
    let j := order (u i) (order (u i) s)
    refine ⟨i,j,diff,?_⟩
    have g := h.maps u i j
    rw [show order (u i) j=s from order_undo _ _,←l,name] at g
    exact g
  rintro ⟨i,s,diff,rfl⟩ e
  rw [h.table_at a,h.table_at b] at e
  exact diff ((order_bit _ _ _).mp (h.label_inj e).2)

theorem mixed (h : Spec n rows cols ρ c x)
    (a : Table n (puzzle n rows (x (off I))) U)
    (b : Table n (puzzle n rows (x (on I))) V) (hp : inside n p) :
    U p≠V p ↔ ∃ i s, p=seat n ρ c x i s := by
  rw [h.changes a b hp]
  simp [off,on]

theorem relative (h : Spec n rows cols ρ c x)
    (b : Table n (puzzle n rows (x (on I))) V) (i : I) (s : Slot) :
    puzzle n rows (x (off I)) (V (seat n ρ c x i s))=seat n ρ c x i (spin s) := by
  rw [h.table_at b]
  exact h.maps_off i (spin s)

theorem relative_fixed (h : Spec n rows cols ρ c x)
    (b : Table n (puzzle n rows (x (on I))) V) (hp : inside n p)
    (miss : ∀ i s, p≠seat n ρ c x i s) : puzzle n rows (x (off I)) (V p)=p := by
  have a := tableOf_ok (h.perm (off I))
  have eq : tableOf n (puzzle n rows (x (off I))) p=V p := by
    apply Classical.byContradiction
    intro e
    obtain ⟨i,s,g⟩ := (h.mixed a b hp).mp e
    exact miss i s g
  exact (congrArg (puzzle n rows (x (off I))) eq.symm).trans ((a.reverse (h.perm _)).2 _ hp)

#print axioms where_diff
#print axioms changes
#print axioms mixed
#print axioms relative
#print axioms relative_fixed

end Spec
end LoopLock.ThreeWay
