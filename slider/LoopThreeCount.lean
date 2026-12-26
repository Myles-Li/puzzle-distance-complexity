-- SPDX-License-Identifier: MIT
import LoopThreeSum

/-!
按格汉明距离等于赋值汉明距离的三倍。位表可以为空，
结论同时适用于任意两张赋值表和两个端点表。
-/
namespace LoopLock.ThreeWay
open Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board} {u v w : I → Bool}
    {p : Cell} {i j : I} {s t : Slot}

def ham {α β : Type} [DecidableEq β] (l : List α) (a b : α → β) :=
  (l.filter (fun i => decide (a i≠b i))).length

def differences (n : Int) (U V : Board) := ham (cells n.toNat n.toNat) U V

def scatter (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (u v : I → Bool) : List I → List Cell
  | [] => []
  | i::ids =>
    let tail := scatter n ρ c x u v ids
    if u i=v i then tail else
      seat n ρ c x i .a::seat n ρ c x i .b::seat n ρ c x i .d::tail

theorem scatter_length (n : Int) (ρ c : I → Int) (x : (I → Bool) → Int → Int → Int)
    (u v : I → Bool) (ids : List I) :
    (scatter n ρ c x u v ids).length=3*ham ids u v := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    unfold ham at *
    by_cases e : u i=v i <;> simp [scatter,List.filter_cons,e,ih] <;> omega

theorem mem_scatter (p : Cell) (ids : List I) :
    p∈scatter n ρ c x u v ids ↔
      ∃ i s, i∈ids ∧ u i≠v i ∧ p=seat n ρ c x i s := by
  induction ids with
  | nil => simp [scatter]
  | cons j ids ih =>
    constructor
    · intro m
      have tail (a : p∈scatter n ρ c x u v ids) :
          ∃ i s, i∈j::ids ∧ u i≠v i ∧ p=seat n ρ c x i s := by
        obtain ⟨i,s,h,d,e⟩ := ih.mp a
        exact ⟨i,s,List.mem_cons.mpr (.inr h),d,e⟩
      simp only [scatter] at m
      split at m
      · exact tail m
      rename_i h
      simp only [List.mem_cons] at m
      rcases m with e|e|e|m
      · exact ⟨j,.a,List.mem_cons_self _ _,h,e⟩
      · exact ⟨j,.b,List.mem_cons_self _ _,h,e⟩
      · exact ⟨j,.d,List.mem_cons_self _ _,h,e⟩
      exact tail m
    rintro ⟨i,s,m,d,e⟩
    rcases List.mem_cons.mp m with h|h
    · subst j
      cases s <;> simp [scatter,d,e]
    have a := ih.mpr ⟨i,s,h,d,e⟩
    by_cases b : u j=v j <;> simp [scatter,b,a]

namespace Spec

theorem clean_scatter (h : Spec n rows cols ρ c x) (u v : I → Bool)
    {ids : List I} (clean : Clean ids) : Clean (scatter n ρ c x u v ids) := by
  induction ids with
  | nil => exact True.intro
  | cons i ids ih =>
    simp only [scatter]
    split
    · exact ih clean.2
    have away (s : Slot) : seat n ρ c x i s∉scatter n ρ c x u v ids := by
      intro mem
      obtain ⟨j,t,m,_,e⟩ := (mem_scatter _ _).mp mem
      exact clean.1 ((h.seat_inj e).1.symm ▸ m)
    have ne (s t : Slot) (a : s≠t) : seat n ρ c x i s≠seat n ρ c x i t :=
      fun e => a (h.seat_inj e).2
    refine ⟨?_,?_,away .d,ih clean.2⟩
    · intro m
      rcases List.mem_cons.mp m with e|m
      · exact ne .a .b (by decide) e
      exact (List.mem_cons.mp m).elim (ne .a .d (by decide)) (away .a)
    exact fun m => (List.mem_cons.mp m).elim (ne .b .d (by decide)) (away .b)

theorem hamming (h : Spec n rows cols ρ c x) {ids : List I}
    (clean : Clean ids) (all : ∀ i, i∈ids)
    (a : Table n (puzzle n rows (x u)) U) (b : Table n (puzzle n rows (x v)) V) :
    differences n U V=3*ham ids u v := by
  rw [←scatter_length n ρ c x u v ids]
  unfold differences ham
  refine same_length (clean_filter (clean_cells _ _) _) (h.clean_scatter u v clean) ?_
  intro p
  rw [List.mem_filter,mem_board,mem_scatter]
  constructor
  · rintro ⟨hp,d⟩
    obtain ⟨i,s,ne,e⟩ := (h.changes a b hp).mp (of_decide_eq_true d)
    exact ⟨i,s,all i,ne,e⟩
  rintro ⟨i,s,_,ne,rfl⟩
  have hp := h.seat_inside i s
  exact ⟨hp,decide_eq_true ((h.changes a b hp).mpr ⟨i,s,ne,rfl⟩)⟩

theorem endpoint_count (h : Spec n rows cols ρ c x) {ids : List I}
    (clean : Clean ids) (all : ∀ i, i∈ids)
    (a : Table n (puzzle n rows (x (off I))) U)
    (b : Table n (puzzle n rows (x (on I))) V) :
    differences n U V=3*ids.length := by
  rw [h.hamming clean all a b]
  have e : ham ids (off I) (on I)=ids.length := by
    clear clean all
    induction ids <;> simp_all [ham,off,on,List.filter_cons]
  rw [e]

#print axioms clean_scatter
#print axioms hamming
#print axioms endpoint_count

end Spec
end LoopLock.ThreeWay
