-- SPDX-License-Identifier: MIT
import MDClaim
/-!
统一长度的二位方向编码。前 j 对比特作方向，余下各对必须等于 00。
逐行核对有效分支的数目与直接枚举长度恰为 j 的字相同。
-/
namespace MDBudget.Weighted
open Digits
abbrev Sym := Bool × Bool
abbrev Check := List Sym → Option Bool

def four (f : Sym → Row) : Row :=
  f (false,false)++f (false,true)++f (true,false)++f (true,true)

theorem four_len (f : Sym → Row) (m : Nat) (h : ∀ s,(f s).length=m) :
    (four f).length=m*4 := by
  simp only [four,List.length_append,h]
  omega

theorem put (x y : Row) :
    tally (x++y)=((tally x).1+(tally y).1,(tally x).2+(tally y).2) := by
  induction x with
  | nil => simp [tally]
  | cons a xs ih =>
    change tally (a::(xs++y))=_
    rcases a with _|(_|_) <;> simp only [tally,ih,Prod.mk.injEq,true_and,and_true]
    all_goals first | trivial | omega

def pad : Nat → Option Bool → Row
  | 0,v => [v]
  | k+1,v => four (fun a => pad k (if a=(false,false) then v else none))

theorem pad_len (k : Nat) (v : Option Bool) : (pad k v).length=4^k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pad,Nat.pow_succ]; exact four_len _ _ (fun _ => ih _)

theorem pad_one (k : Nat) (v : Option Bool) : tally (pad k v)=tally [v] := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [pad]
    simp [four,put,ih,tally]

def row : Nat → Nat → Check → Row
  | 0,p,g => pad p (g [])
  | k+1,p,g => four (fun a => row k p (fun ds => g (a::ds)))

theorem row_len (k p : Nat) (g : Check) : (row k p g).length=4^(p+k) := by
  induction k generalizing g with
  | zero => exact pad_len _ _
  | succ k ih =>
    rw [row,Nat.add_succ,Nat.pow_succ]
    exact four_len _ _ (fun _ => ih _)

theorem row_same (k p : Nat) (g : Check) : tally (row k p g)=tally (row k 0 g) := by
  induction k generalizing g with
  | zero => exact pad_one _ _
  | succ k ih =>
    rw [row,row]
    simp only [four,put,ih]

def indices : Nat → List Nat
  | 0 => []
  | k+1 => indices k++[k]

theorem tail (j k : Nat) (xs : List Nat) (h : j∈xs++[k]) : j∈xs ∨ j=k := by
  induction xs with
  | nil => exact .inr (by simpa using h)
  | cons x xs ih =>
    change j∈x::(xs++[k]) at h
    rcases List.mem_cons.mp h with e|e
    · exact .inl (List.mem_cons.mpr (.inl e))
    rcases ih e with u|u
    · exact .inl (List.mem_cons_of_mem _ u)
    exact .inr u

theorem lengths (k : Nat) :
    (indices k).length=k ∧ ∀ j,j∈indices k → j<k := by
  induction k with
  | zero => simp [indices]
  | succ k ih =>
    rw [indices,List.length_append,ih.1]
    refine ⟨rfl,?_⟩
    intro j z
    rcases tail j k _ z with u|u
    · exact Nat.lt_succ_of_lt (ih.2 j u)
    omega

def padded (L : Nat) (g : Check) : Table :=
  (indices (L+1)).map (fun j => row j (L-j) g)

def actual (L : Nat) (g : Check) : List Tally :=
  (indices (L+1)).map (fun j => tally (row j 0 g))

theorem correct (L : Nat) (g : Check) :
    (padded L g).length=L+1 ∧ (∀ r,r∈padded L g → r.length=4^L) ∧
    (padded L g).map tally=actual L g := by
  unfold padded actual
  rw [List.length_map,(lengths _).1,List.map_map]
  refine ⟨rfl,?_,?_⟩
  · intro r h
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp h
    have w := (lengths _).2 _ t
    rw [row_len,Nat.sub_add_cancel (show j≤L by omega)]
  simp only [Function.comp_def,row_same]

theorem votes_ok (L : Nat) (g : Check) :
    side L<count L (padded L g) ↔ first (actual L g) := by
  obtain ⟨s,t,u⟩ := correct L g
  rw [fair _ _ s t,u]

theorem tested (L k : Nat) (g : Check) :
    side L<count L (focus k (padded L g)) ↔ first (actual L g) ∧ seen (actual L g)=some k := by
  obtain ⟨s,t,u⟩ := correct L g
  rw [claimed _ _ _ s t,u]

#print axioms correct
#print axioms votes_ok
#print axioms tested
end MDBudget.Weighted
