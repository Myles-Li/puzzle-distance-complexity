-- SPDX-License-Identifier: MIT
import LoopChoiceTable
import LoopChoiceAssign

/-!
按格给出的两个端点表。所有置换补全与布尔赋值精确对应，
每个变量只需检查一个现格。对给定的标签位置函数也保留逐字可达判断。
-/
namespace LoopLock.Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A P : Board}

/-- 逐位读现格，比较该格内的标签是否正好是共同前驱。 -/
def tableRead (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (A : Board) (i : I) : Bool :=
  if A (lane n (x (off I)) (ρ i) (c i))=lane n (x (off I)) (ρ i) (c i-1)
  then false else true

namespace Spec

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

end LoopLock.Choice
