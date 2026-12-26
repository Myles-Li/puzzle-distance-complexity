-- SPDX-License-Identifier: MIT
import GridCut
import FiniteUpper

/-!
管号和题面都从同一序列的实际微块生成。每一枚牌按最终所在位置查找其初始标签。
接口只需表中的各块互不冲突且在有限方盘内，不预设题面读出的任何置换。
-/
namespace Grid
open TileCharge Physical

def lookup (x : Cell) : List Mark → Option Mark
  | [] => none
  | m::ms => if x ∈ m.labels then some m else lookup x ms

def assign (owner : Mark → Nat) (ms : List Mark) : Pipe :=
  fun x => (lookup x ms).map owner

def letter (m : Mark) (x : Cell) : Cell :=
  if x = m.b then m.a else if x = m.d then m.b else if x = m.a then m.d else x

def readCell (ms : List Mark) (x : Cell) : Cell :=
  match lookup x ms with
  | none => x
  | some m => letter m x

def board {n : Nat} (β : Pos n) (ms : List Mark) : Board n :=
  fun p => Upper.index β (readCell ms (emb p))

variable {n : Nat} {β : Pos n} {m : Mark} {x : Cell}
variable {ms : List Mark} {owner : Mark → Nat} {j : Nat}

theorem in_table (mem : m ∈ ms) (hx : x ∈ m.labels) : x ∈ coverList ms := by
  induction ms with
  | nil => contradiction
  | cons u us ih =>
    rw [coverList,append_mem]
    rcases List.mem_cons.mp mem with eq | tail
    · subst u
      exact .inl hx
    exact .inr (ih tail)

theorem separate {s t : List Cell} (uniq : Unique (s++t)) (mem : x ∈ s) : x ∉ t := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    rw [List.cons_append,Unique] at uniq
    rcases List.mem_cons.mp mem with eq | old
    · subst x
      exact fun hin => uniq.1 ((append_mem _ _ _).mpr (.inr hin))
    exact ih uniq.2 old

theorem lookup_hit (uniq : Unique (coverList ms)) (mem : m ∈ ms) (hx : x ∈ m.labels) :
    lookup x ms = some m := by
  induction ms with
  | nil => contradiction
  | cons u us ih =>
    rw [lookup]
    rcases List.mem_cons.mp mem with eq | tail
    · subst u
      rw [if_pos hx]
    rw [coverList] at uniq
    have no : x ∉ u.labels := fun h => separate uniq h (in_table tail hx)
    rw [if_neg no]
    exact ih (peel _ _ uniq).2 tail

theorem lookup_member (hit : lookup x ms = some m) : m ∈ ms ∧ x ∈ m.labels := by
  induction ms with
  | nil => contradiction
  | cons u us ih =>
    rw [lookup] at hit
    split at hit
    · next h =>
      have eq := Option.some.inj hit
      subst m
      exact ⟨by simp,h⟩
    obtain ⟨hm,hx⟩ := ih hit
    exact ⟨by simp [hm],hx⟩

theorem assign_member (hit : assign owner ms x = some j) :
    ∃ m, m ∈ ms ∧ x ∈ m.labels ∧ owner m = j := by
  unfold assign at hit
  cases k : lookup x ms with
  | none => simp [k] at hit
  | some m =>
    simp [k] at hit
    exact ⟨m,(lookup_member k).1,(lookup_member k).2,hit⟩

theorem assign_here (uniq : Unique (coverList ms)) (mem : m ∈ ms)
    (hx : x ∈ m.labels) (owner : Mark → Nat) :
    assign owner ms x = some (owner m) := by
  simp [assign,lookup_hit uniq mem hx]

theorem board_fixed {p : Pos n} (hit : assign owner ms (emb p) = none) :
    board β ms p = p := by
  unfold assign at hit
  cases k : lookup (emb p) ms with
  | none => simp [board,readCell,k]
  | some m => simp [k] at hit

theorem label_values (m : Mark) :
    letter m m.b = m.a ∧ letter m m.d = m.b ∧
      letter m m.a = m.d ∧ letter m m.g = m.g := by
  have uniq := m.uniques.2
  simp [Unique,Mark.labels] at uniq
  simp [letter,uniq.1.1,uniq.1.2.1,Ne.symm uniq.2.1.1,Ne.symm uniq.1.2.2,
    Ne.symm uniq.2.1.2,Ne.symm uniq.2.2]

theorem board_square (β : Pos n) (uniq : Unique (coverList ms)) (mem : m ∈ ms)
    (fit : ∀ x, x ∈ m.labels → Upper.On n x) : Square (board β ms) m := by
  have at_cell : ∀ x y, x ∈ m.labels → y ∈ m.labels → letter m x = y →
      Contains (board β ms) y x := by
    intro x y hx hy eq
    obtain ⟨p,rfl⟩ := fit _ hx
    refine ⟨p,rfl,?_⟩
    simp [board,readCell,lookup_hit uniq mem hx,eq,Upper.emb_index β (fit _ hy)]
  obtain ⟨b,d,a,g⟩ := label_values m
  exact ⟨at_cell _ _ (by simp [Mark.labels]) (by simp [Mark.labels]) b,
    at_cell _ _ (by simp [Mark.labels]) (by simp [Mark.labels]) d,
    at_cell _ _ (by simp [Mark.labels]) (by simp [Mark.labels]) a,
    at_cell _ _ (by simp [Mark.labels]) (by simp [Mark.labels]) g⟩

#print axioms assign_member
#print axioms board_fixed
#print axioms board_square

end Grid
