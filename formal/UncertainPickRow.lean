-- SPDX-License-Identifier: MIT
-- 每个选择点恰好对应一条独立标记行。该行编号只用于证明，不参加棋盘计算。
import UncertainExact
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

theorem pin_inject {l : List I} (p : distinct (l.map G.pin))
    (i j : I) (a : i∈l) (b : j∈l) (e : G.pin i=G.pin j) : i=j := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    rw [List.map_cons,distinct] at p
    rcases List.mem_cons.mp a with a|a
    · subst i
      rcases List.mem_cons.mp b with b|b
      · exact b.symm
      exact (p.1 (List.mem_map.mpr ⟨_,b,e.symm⟩)).elim
    rcases List.mem_cons.mp b with b|b
    · subst j
      exact (p.1 (List.mem_map.mpr ⟨_,a,e⟩)).elim
    exact ih p.2 a b

theorem singletons {u : Int → Int} {vs rs : List Int} (h : Bundle 1 u vs rs) :
    rs.map u=vs := by
  induction h with
  | nil => rfl
  | @cons v vs chunk tail len fix _ ih =>
    rw [List.map_append,ih]
    cases chunk with
    | nil => contradiction
    | cons r l =>
      have d := fix r (List.mem_cons_self _ _)
      cases l with
      | nil => simp [d]
      | cons k l => simp at len

structure Held (G : Net I) (ρ : I → Int) : Prop where
  member : ∀ i, ρ i∈G.rows
  read : ∀ i, G.own (ρ i)=G.pin i
  unique : ∀ i j, ρ i=ρ j → i=j
  rest : ∀ r, r∈G.rows → (∀ i, ρ i≠r) → G.own r∈G.base

theorem hold (h : G.Sound) : ∃ ρ, G.Held ρ := by
  have e := singletons G.pin_bundle
  have f (i : I) : ∃ r, r∈G.added ∧ G.own r=G.pin i := by
    have a := h.chosen i
    rw [←e] at a
    exact List.mem_map.mp a
  let ρ := fun i => Classical.choose (f i)
  have pick (i : I) : ρ i∈G.added ∧ G.own (ρ i)=G.pin i := Classical.choose_spec (f i)
  refine ⟨ρ,⟨?_,fun i => (pick i).2,?_,?_⟩⟩
  · intro i; rw [rows_pair]; exact mem_cat.mpr (.inr (pick i).1)
  · intro i j eq
    exact pin_inject (distinct_cat.mp h.diff).2.1 i j (h.all i) (h.all j)
      (by rw [←(pick i).2,←(pick j).2,eq])
  intro r m away
  rw [rows_pair] at m
  rcases mem_cat.mp m with m|m
  · exact G.main_bundle.mem _ m
  have v := G.pin_bundle.mem _ m
  obtain ⟨i,_,q⟩ := List.mem_map.mp v
  have d : distinct (G.added.map G.own) := by rw [e]; exact (distinct_cat.mp h.diff).2.1
  exact (away i (map_inj d _ _ (pick i).1 m ((pick i).2.trans q))).elim

#print axioms hold
end LoopLock.Family.Net

