-- SPDX-License-Identifier: MIT
import RunCap
import GridPaint

/-!
一枚三循环的可实现性。与求短路的树结构无关；
允许空格绕行，旋转完成后回到同一位置。
-/
namespace Physical.Sync
open TileCharge Grid PuzzleLogic Upper
variable {n : Nat} {β p q t : Pos n} {m : Mark} {ms : List Mark}

theorem bare (ms : List Mark) (β p : Pos n) (miss : emb p ∉ coverList ms) :
    board β ms p = p := by
  apply board_fixed (owner := fun _ => 0)
  unfold assign
  cases e : Grid.lookup (emb p) ms with
  | none => rfl
  | some u =>
    obtain ⟨a,b⟩ := lookup_member e
    exact False.elim (miss (in_table a b))

theorem indices_distinct (β : Pos n) (fit : ∀ x, x ∈ m.labels → On n x) :
    index β m.a ≠ index β m.b ∧ index β m.a ≠ index β m.d ∧ index β m.b ≠ index β m.d := by
  have neq {x y} (hx : x ∈ m.labels) (hy : y ∈ m.labels) (ne : x ≠ y) :
      index β x ≠ index β y := by
    intro e
    apply ne
    rw [← emb_index β (fit x hx),← emb_index β (fit y hy),e]
  have uniq := m.uniques.2
  simp [Unique,Mark.labels] at uniq
  exact ⟨neq (by simp [Mark.labels]) (by simp [Mark.labels]) uniq.1.1,
    neq (by simp [Mark.labels]) (by simp [Mark.labels]) uniq.1.2.1,
    neq (by simp [Mark.labels]) (by simp [Mark.labels]) uniq.2.1.1⟩


theorem board_insert (β : Pos n) (uniq : Unique (coverList (m::ms)))
    (fit : ∀ x, x ∈ m.labels → On n x) :
    board β (m::ms) = trade (trade (board β ms) (index β m.b) (index β m.d))
      (index β m.a) (index β m.b) := by
  have sq := board_square β uniq (List.mem_cons.mpr (.inl rfl)) fit
  have fresh (x : Cell) (hx : x ∈ m.labels) : board β ms (index β x) = index β x := by
    apply bare
    rw [emb_index β (fit _ hx)]
    exact separate uniq hx
  have free_a := fresh m.a (by simp [Mark.labels])
  have free_b := fresh m.b (by simp [Mark.labels])
  have free_d := fresh m.d (by simp [Mark.labels])
  obtain ⟨ab,ad,bd⟩ := indices_distinct β fit
  funext p
  by_cases here : emb p ∈ m.labels
  · obtain ⟨x,at_p⟩ : ∃ x, x ∈ m.labels ∧ p = index β x :=
      ⟨emb p,here,(index_emb β p).symm⟩
    rw [at_p.2]
    have hx := at_p.1
    simp only [Mark.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [containsAt β sq.2.2.1]
      simp [trade,free_d]
    · rw [containsAt β sq.1]
      simp [trade,free_a,ab,ad,Ne.symm ab]
    · rw [containsAt β sq.2.1]
      simp [trade,free_b,Ne.symm ad,Ne.symm bd]
    obtain ⟨gd,gb,_,ga⟩ := distinctSites β sq
    rw [containsAt β sq.2.2.2]
    simp [trade,gd,gb,ga,fresh m.g (by simp [Mark.labels])]
  have away {x : Cell} (hx : x ∈ m.labels) : p ≠ index β x :=
    fun eq => here (by rw [eq,emb_index β (fit x hx)]; exact hx)
  simp [trade,away (x:=m.a) (by simp [Mark.labels]),away (x:=m.b) (by simp [Mark.labels]),
    away (x:=m.d) (by simp [Mark.labels]),board,readCell,Grid.lookup,here]


theorem one_loop (large : 5 ≤ n) (uniq : Unique (coverList (m::ms)))
    (fit : ∀ x, x ∈ m.labels → On n x) (free : emb β ∉ m.labels) :
    SlideCore.Run n (extend (board β ms)) (extend (board β (m::ms)))
      (point β) (point β) (1408*(n+n)) := by
  have away {x : Cell} (hx : x ∈ m.labels) : point β ≠ point (index β x) := by
    intro e
    have same := congrArg emb (inject e)
    rw [emb_index β (fit x hx)] at same
    exact free (same.symm ▸ hx)
  obtain ⟨ab,ad,bd⟩ := indices_distinct β fit
  have triple : SlideCore.Lane.Triple (0,0) n n (point β) (point (index β m.a))
      (point (index β m.b)) (point (index β m.d)) :=
    ⟨SlideCore.Finishing.here (inside _),SlideCore.Finishing.here (inside _),
      SlideCore.Finishing.here (inside _),SlideCore.Finishing.here (inside _),
      ⟨away (by simp [Mark.labels]),away (by simp [Mark.labels]),away (by simp [Mark.labels])⟩,
      fun e => ab (inject e),fun e => ad (inject e),fun e => bd (inject e)⟩
  rw [board_insert β uniq fit,swap,swap]
  exact triple.tricycle (SlideCore.Finishing.whole large) _

#print axioms board_insert
#print axioms one_loop

end Physical.Sync
