-- SPDX-License-Identifier: MIT
-- 两类副本分开取样。漏掉普通点每个至少多付一对滑步，漏掉选择点只需抵消潜在收益。
import UncertainSize
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

structure Sample (G : Net I) (good : Int → Prop) (c b : List Int) (k : Nat) : Prop where
  free : ∀ r, r∈c → r∈G.rows ∧ good r
  charge : ∀ r, r∈b → r∈G.rows ∧ ¬good r
  clean : distinct b
  once : distinct (c.map G.own)
  sum : G.absolute+(k : Int)≤isum G.earn (c.map G.own)+(b.length : Int)
  many : G.base.length≤c.length+k
  kept : k=0 → ∀ v, v∈G.base → v∈c.map G.own

theorem before_pins {v : Int} {u a c b d : List Int} {t : Nat} {good : Int → Prop}
    (p : Picks t G.own good u a c b d) (m : v∈c.map G.own) : v∈u :=
  (p.order.members v).mp (mem_cat.mpr (.inl m))

theorem after_pins {v : Int} {u a c b d : List Int} {t : Nat} {good : Int → Prop}
    (p : Picks t G.own good u a c b d) (m : v∈b.map G.own) : v∈u :=
  (p.order.members v).mp (mem_cat.mpr (.inr m))

theorem sample (h : G.Sound) (good : Int → Prop) : ∃ c b k, Sample G good c b k := by
  have d := distinct_cat.mp h.diff
  have e := distinct_cat.mp G.marks_pair
  obtain ⟨c,m,b,p⟩ := chooseRows G.main_bundle (by decide) d.1 e.1 good
  obtain ⟨t,r,z,q⟩ := chooseRows G.pin_bundle (by decide) d.2.1 e.2.1 good
  refine ⟨c++t,b++z,m.length,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i a
    rw [rows_pair,mem_cat]
    rcases mem_cat.mp a with y|y
    · exact ⟨.inl (p.free i y).1,(p.free i y).2⟩
    exact ⟨.inr (q.free i y).1,(q.free i y).2⟩
  · intro i a
    rw [rows_pair,mem_cat]
    rcases mem_cat.mp a with y|y
    · exact ⟨.inl (p.charged i y).1,(p.charged i y).2⟩
    exact ⟨.inr (q.charged i y).1,(q.charged i y).2⟩
  · exact distinct_cat.mpr ⟨p.diff,q.diff,
      fun i a f => e.2.2 i (p.charged i a).1 (q.charged i f).1⟩
  · rw [List.map_append]
    exact distinct_cat.mpr ⟨(distinct_cat.mp p.order.diff).1,(distinct_cat.mp q.order.diff).1,
      fun i a f => d.2.2 _ (before_pins p a) (before_pins q f)⟩
  · rw [absolute,vs,isum_cat,←reorder d.1 p.order,←reorder d.2.1 q.order,isum_cat,
      isum_cat,List.map_append,isum_cat,List.length_append,p.count,q.count]
    have x := total_lt (l:=m.map G.own) G.earn 7 (fun _ f => small_earn h (after_pins p f))
    have y := total_lt (l:=r.map G.own) G.earn 1
      (fun _ f => by rw [unit_earn h (after_pins q f)]; exact Int.le_refl _)
    rw [List.length_map] at x y
    omega
  · have s := p.order.len d.1
    rw [List.length_append,List.length_map,List.length_map] at s
    rw [List.length_append]
    omega
  · intro a v f
    have g := (p.order.members v).mpr f
    have u : m=[] := by cases m with
      | nil => rfl
      | cons _ _ => rw [List.length_cons] at a; omega
    rw [u,List.map_nil,List.append_nil] at g
    rw [List.map_append]; exact mem_cat.mpr (.inl g)

#print axioms sample
end LoopLock.Family.Net

