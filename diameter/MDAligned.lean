-- SPDX-License-Identifier: MIT
-- 在每条原线上查找下一次交叉，提取接线片段。
import MDSegments
namespace MDGrid
open MDScene DirectedTRVB
variable {T C X : Type}

theorem low_inj {i j : Pin T C} (e : low (X:=X) i = low j) : i=j := by
  cases i <;> cases j <;> simp [low] at e ⊢
  exact e

theorem low_ne (i : Pin T C) (z : X × Bool) : low i ≠ cross z := by
  cases i <;> simp [low,cross]

theorem high_inj {x y : X × Bool} (e : cross (T:=T) (C:=C) x = cross y) : x=y :=
  Sum.inr.inj (Option.some.inj e)

theorem low_absent (i : Pin T C) (l : List (X × Bool)) : low i ∉ l.map cross := by
  intro m
  obtain ⟨z,_,e⟩ := List.mem_map.mp m
  exact low_ne _ _ e.symm

abbrev Target (T C X : Type) := Wide T C X → Part × Wide T C X

namespace Rope
variable {a : Rope X} {port : X × Bool → Bool → Spot}

theorem Linked.enters (h : Linked port a) {z} (m : z ∈ a.marks) :
    port z false ∈ a.cells := by
  induction a with
  | done => contradiction
  | more b q t ih =>
    apply mem_cat.mpr
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl (h.2.1 ▸ b.stop_in)
    exact .inr (ih h.2.2.2 m)

theorem Linked.clean (h : Linked port a) (f : Fresh a.cells) : Fresh a.marks := by
  induction a with
  | done => trivial
  | more b q t ih =>
    obtain ⟨_,ft,no⟩ := fresh_cat.mp f
    refine ⟨?_,ih h.2.2.2 ft⟩
    intro m
    exact no _ b.stop_in (h.2.1.symm ▸ h.2.2.2.enters m)

def Aligned (g : Target T C X) (d : Wide T C X) :
    Wide T C X → Rope X → Prop
  | s,.done b => g s = (b,d)
  | s,.more b z t => g s = (b,cross z) ∧ Aligned g d (cross z) t

variable {g : Target T C X} {s d i j : Wide T C X} {z : X × Bool}

def starts (s : Wide T C X) (a : Rope X) := s :: a.marks.map cross
def ends (d : Wide T C X) (a : Rope X) := a.marks.map cross ++ [d]

theorem Aligned.chain (e : Aligned g d s a) :
    MDScene.chain (fun x y => (g x).2=y) s (a.marks.map cross) d := by
  induction a generalizing s with
  | done b => exact congrArg Prod.snd e
  | more b z t ih => exact ⟨congrArg Prod.snd e.1,ih e.2⟩

theorem Aligned.endpoints (e : Aligned g d s a)
    (o : Wide T C X → Bool → Spot)
    (p : ∀ z b, o (cross z) b = port z b)
    (h : Linked port a) (x : a.start=o s true) (y : a.stop=o d false)
    (m : i ∈ starts s a) :
    (g i).1.start = o i true ∧ (g i).1.stop = o (g i).2 false ∧ (g i).1.valid := by
  induction a generalizing s with
  | done b =>
    have eq : i=s := (List.mem_cons.mp m).resolve_right (List.not_mem_nil _)
    subst i
    rw [show g s = (b,d) from e]
    exact ⟨x,y,h⟩
  | more b z t ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [e.1]
      exact ⟨x,h.2.1.trans (p z false).symm,h.1⟩
    exact ih e.2 h.2.2.2 (h.2.2.1.trans (p z true).symm) y m

theorem Aligned.part (e : Aligned g d s a) (m : i ∈ starts s a) :
    (∀ v ∈ (g i).1.cells, v ∈ a.cells) ∧
    (Fresh a.cells → Fresh (g i).1.cells) ∧ (g i).2 ∈ ends d a := by
  induction a generalizing s with
  | done b =>
    have eq : i=s := (List.mem_cons.mp m).resolve_right (List.not_mem_nil _)
    subst i
    rw [show g s = (b,d) from e]
    exact ⟨fun _ m => m,id,by simp [ends,marks]⟩
  | more b z t ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [e.1]
      exact ⟨fun _ m => mem_cat.mpr (.inl m),fun f => (fresh_cat.mp f).1,
        by simp [ends,marks]⟩
    obtain ⟨f,c,p⟩ := ih e.2 m
    exact ⟨fun _ m => mem_cat.mpr (.inr (f _ m)),fun h => c (fresh_cat.mp h).2.1,
      List.mem_cons_of_mem _ p⟩

theorem Aligned.disjoint (e : Aligned g d s a) (f : Fresh a.cells)
    (i₀ : i ∈ starts s a) (j₀ : j ∈ starts s a) (v : Spot)
    (hi : v ∈ (g i).1.cells) (hj : v ∈ (g j).1.cells) : i=j := by
  induction a generalizing s with
  | done =>
    exact ((List.mem_cons.mp i₀).resolve_right (List.not_mem_nil _)).trans
      ((List.mem_cons.mp j₀).resolve_right (List.not_mem_nil _)).symm
  | more b z t ih =>
    obtain ⟨_,ft,no⟩ := fresh_cat.mp f
    rcases List.mem_cons.mp i₀ with ei|mi <;> rcases List.mem_cons.mp j₀ with ej|mj
    · exact ei.trans ej.symm
    · rw [ei,e.1] at hi
      exact False.elim (no _ hi ((e.2.part mj).1 _ hj))
    · rw [ej,e.1] at hj
      exact False.elim (no _ hj ((e.2.part mi).1 _ hi))
    exact ih e.2 ft mi mj
theorem Aligned.unique (e : Aligned g d s a) (f : Fresh a.marks)
    (off : d ∉ a.marks.map cross)
    (i₀ : i ∈ starts s a) (j₀ : j ∈ starts s a) (same : (g i).2=(g j).2) : i=j := by
  induction a generalizing s with
  | done =>
    exact ((List.mem_cons.mp i₀).resolve_right (List.not_mem_nil _)).trans
      ((List.mem_cons.mp j₀).resolve_right (List.not_mem_nil _)).symm
  | more b z t ih =>
    obtain ⟨ne,abs⟩ := not_or.mp (fun x => off (List.mem_cons.mpr x))
    have no : cross z ∉ ends d t := by
      intro m
      rcases mem_cat.mp m with m|m
      · obtain ⟨x,mem,h⟩ := List.mem_map.mp m
        exact f.1 (high_inj h ▸ mem)
      exact ne (by simpa [eq_comm] using m)
    rcases List.mem_cons.mp i₀ with ei|mi <;> rcases List.mem_cons.mp j₀ with ej|mj
    · exact ei.trans ej.symm
    · rw [ei,e.1] at same
      dsimp only at same
      exact False.elim (no (same.symm ▸ (e.2.part mj).2.2))
    · rw [ej,e.1] at same
      dsimp only at same
      exact False.elim (no (same ▸ (e.2.part mi).2.2))
    exact ih e.2 f.2 abs mi mj

theorem Aligned.surj (e : Aligned g d s a) (m : i ∈ ends d a) :
    ∃ j, (g j).2=i := by
  induction a generalizing s with
  | done b =>
    have eq : i=d := by simpa [ends,marks] using m
    exact ⟨s,(congrArg Prod.snd (show g s=(b,d) from e)).trans eq.symm⟩
  | more b z t ih =>
    rcases List.mem_cons.mp m with eq|mem
    · exact ⟨s,(congrArg Prod.snd e.1).trans eq.symm⟩
    exact ih e.2 mem

variable [DecidableEq T] [DecidableEq C] [DecidableEq X]
def seek (d : Wide T C X) : Wide T C X → Rope X → Target T C X
  | _,.done b,_ => (b,d)
  | s,.more b z t,i => if i=s then (b,cross z) else seek d (cross z) t i

theorem aligned_seek (f : Fresh a.marks)
    (off : s ∉ a.marks.map cross)
    (eq : ∀ i ∈ starts s a, g i = seek d s a i) : Aligned g d s a := by
  induction a generalizing s with
  | done b => exact eq s (by simp [starts])
  | more b z t ih =>
    refine ⟨(eq s (by simp [starts])).trans (by simp [seek]),ih f.2 ?_ ?_⟩
    · intro m
      obtain ⟨x,mem,h⟩ := List.mem_map.mp m
      exact f.1 (high_inj h ▸ mem)
    intro i m
    have ne : i ≠ s := fun h => off (h ▸ m)
    rw [eq i (List.mem_cons_of_mem _ m),seek,if_neg ne]

end Rope
end MDGrid

