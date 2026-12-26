-- SPDX-License-Identifier: MIT
import LoopThreeLinks

/-!
带符号单列型双表。每个可变行只须读取一个现格就可恢复选择位。
先在标签方向证完整性，再借共同的表生成定理转回按现格查标签。
-/
namespace LoopLock.ThreeWay
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board} {u v w : I → Bool}
    {p : Cell} {i j : I} {s t : Slot}

namespace Spec

export Choice.Spec (outside)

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

theorem tables (h : Spec n rows cols ρ c x) : ExactTables n rows x := by
  intro U V u v A
  constructor
  · intro m
    have t := tableOf_ok m.1
    have y := m.reverse (u.reverse (h.perm _)) (v.reverse (h.perm _)) t
    obtain ⟨w,agree⟩ := (h.full _).mp y
    refine ⟨w,m.1,?_⟩
    intro p hp
    rw [←agree p hp]
    exact (t.reverse m.1).2 _ hp
  rintro ⟨w,t⟩
  exact (h.admissible w).reverse u v t

theorem table_read (h : Spec n rows cols ρ c x) {w : I → Bool}
    (t : Table n (puzzle n rows (x w)) A) : tableRead n ρ c x A=w := by
  refine Eq.trans ?_ (h.read_exact w)
  funext i
  have eq := t.eq_iff (h.perm w) (h.inner (off I) (ρ i) (c i-1)) (h.inner (off I) (ρ i) (c i))
  simp only [tableRead,readBit,eq]

theorem table_identifies (h : Spec n rows cols ρ c x) {w v : I → Bool}
    (a : Table n (puzzle n rows (x w)) A) (b : Table n (puzzle n rows (x v)) A) : w=v :=
  (h.table_read a).symm.trans (h.table_read b)

theorem recover (h : Spec n rows cols ρ c x)
    (u : Table n (puzzle n rows (x (off I))) U)
    (v : Table n (puzzle n rows (x (on I))) V) :
    Both n U V A ↔ Table n (puzzle n rows (x (tableRead n ρ c x A))) A := by
  constructor
  · intro m
    obtain ⟨w,t⟩ := (h.tables U V u v A).mp m
    rw [h.table_read t]
    exact t
  exact fun t => (h.tables U V u v A).mpr ⟨_,t⟩

theorem reachable (h : Spec n rows cols ρ c x)
    (r : ∀ w, ∃ s, Reaches n (puzzle n rows (x w)) s)
    (u : Table n (puzzle n rows (x (off I))) U)
    (v : Table n (puzzle n rows (x (on I))) V)
    (m : Both n U V A) : ∃ P s, BoardPerm n P ∧ Table n P A ∧ Reaches n P s := by
  obtain ⟨w,t⟩ := (h.tables U V u v A).mp m
  obtain ⟨s,rs⟩ := r w
  exact ⟨_,s,h.perm w,t,rs⟩

#print axioms tables
#print axioms table_read
#print axioms table_identifies
#print axioms recover
#print axioms reachable

end Spec

end LoopLock.ThreeWay
