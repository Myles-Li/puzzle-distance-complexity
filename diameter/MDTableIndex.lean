-- SPDX-License-Identifier: MIT
-- 按块号放入一次，后续每个直线块只读一个槽。数组写入时旧版本不再引用。
import MDTableMarks
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

abbrev Directory := Array (Option (Mark N))
def store (w : Nat) : List (Mark N) → Directory N
  | [] => Array.mkArray (w*w) none
  | x::xs => (store w xs).setD (key w x.site) (some x)

def readAt (w : Nat) (db : Directory N) (q : Block) := db.getD (key w q) none

def directory (w : Nat) (xs : List (Mark N)) : Bill (Directory N) :=
  ⟨store N w xs,4*(w*w)+16*xs.length+5⟩

theorem store_size (w : Nat) (xs : List (Mark N)) :
    (store N w xs).size=w*w := by
  induction xs with
  | nil => exact Array.size_mkArray _ _
  | cons x l ih => rw [store,write_len,ih]

theorem mark_inside (x : Mark N) : inside (width N) x.site := by
  rw [x.placed]
  exact ⟨col_lt N _ _, row_lt N _⟩

theorem marked_unique {x y : Mark N} (h : x.site=y.site) : x=y := by
  rw [x.placed,y.placed] at h
  exact (Mark.eq N x).trans ((congrArg (mark N) (block_inj N h)).trans (Mark.eq N y).symm)

theorem read_spec (xs : List (Mark N)) (q : Block) (h : inside (width N) q)
    (x : Mark N) :
    readAt N (width N) (store N (width N) xs) q = some x ↔ x∈xs ∧ q=x.site := by
  induction xs with
  | nil => rw [readAt,store,blank_read]; simp
  | cons y l ih =>
    have k := mark_inside N y
    have t : key (width N) y.site < (store N (width N) l).size := by
      rw [store_size]; exact key_lt k
    rw [readAt,store,write_read _ _ _ _ _ t,List.mem_cons]
    split
    · rename_i eq
      have u := key_eq k h eq
      constructor
      · intro e
        have z := Option.some.inj e
        subst x; exact ⟨.inl rfl,u.symm⟩
      intro a
      exact congrArg some (marked_unique N (u.trans a.2))
    rename_i ne
    rw [readAt] at ih
    rw [ih]
    constructor
    · exact fun a => ⟨.inr a.1,a.2⟩
    rintro ⟨rfl|m,e⟩
    · exact False.elim (ne (congrArg (key _) e.symm))
    exact ⟨m,e⟩

def reference := store N (width N) ((crossings N).seq.map (mark N))

theorem direct (q : Block) (h : inside (width N) q) :
    readAt N (width N) (reference N) q = (MDGrid.lookup N q).map (mark N) := by
  cases e : MDGrid.lookup N q with
  | some x =>
    exact (read_spec _ _ _ h _).mpr
      ⟨List.mem_map.mpr ⟨x,(crossings N).every x,rfl⟩,(lookup_yes N).mp e⟩
  | none =>
    cases g : readAt N (width N) (reference N) q with
    | none => rfl
    | some x =>
      have t : q=block N x.port := ((read_spec _ _ _ h _).mp g).2.trans x.placed
      have y := (lookup_yes N).mpr t
      rw [e] at y
      contradiction

end MDGrid.Tables
