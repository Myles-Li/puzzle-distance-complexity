-- SPDX-License-Identifier: MIT
-- 从任意无重复有限列表得到一个单圈及其逆。后续用于固定主圈与指定根的重编号。
import ArcNet
namespace ArcNet
open DirectedTRVB Marked

variable {A B : Type}

theorem mapped {l : List A} {f : A → B} (h : Apart l) (inj : Injective f) :
    Apart (l.map f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := h
    refine ⟨?_,ih hl⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact hx (inj eq ▸ hy)

namespace Ring
variable [DecidableEq A]

def first (l : List A) (z : A) :=
  match l with
  | [] => z
  | x::_ => x

def after : List A → A → A → A
  | [],z,_ => z
  | x::l,z,v => if v = x then first l z else after l z v

def back : List A → (A → A) → A → A
  | [],_,v => v
  | x::l,f,v => if f x = v then x else back l f v

theorem inv {l : List A} {f : A → A} {y : A} (h : ∃ x, x ∈ l ∧ f x = y) :
    f (back l f y) = y := by
  induction l with
  | nil => obtain ⟨_,hx,_⟩ := h; contradiction
  | cons x t ih =>
    rw [back]
    split
    · assumption
    · rename_i ne
      obtain ⟨z,hz,hf⟩ := h
      exact ih ⟨z,(List.mem_cons.mp hz).resolve_left (fun e => ne (e ▸ hf)),hf⟩

theorem next_mem (l : List A) (x z : A) : after l z x ∈ l ∨ after l z x = z := by
  induction l with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    rw [after]
    split
    · cases l with
      | nil => exact Or.inr rfl
      | cons y t => exact Or.inl (by simp [first])
    · exact ih.imp_left (fun h => List.mem_cons_of_mem _ h)

theorem skip_head {l : List A} {z : A} (x : A) (hx : x ∈ l)
    (h : Apart l) (nz : z ∉ l) : after l z x ≠ first l z := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨ha,_⟩ := h
    have az : a ≠ z := fun e => nz (by simp [e])
    rw [after]
    change _ ≠ a
    split
    · cases l with
      | nil => exact Ne.symm az
      | cons y t => exact fun e => ha (List.mem_cons.mpr (Or.inl e.symm))
    · intro eq
      rcases next_mem l x z with h | h
      · exact ha (eq ▸ h)
      · exact az (eq.symm.trans h)

theorem inj_aux {l : List A} {z : A} (clean : Apart l)
    (tail : ∀ a r, l = a::r → z ∉ r) :
    ∀ x, x ∈ l → ∀ y, y ∈ l → after l z x = after l z y → x = y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨_,hl⟩ := clean
    have nz := tail a l rfl
    intro x hx y hy eq
    rw [after,after] at eq
    by_cases xa : x = a
    · by_cases ya : y = a
      · exact xa.trans ya.symm
      · rw [if_pos xa,if_neg ya] at eq
        exact False.elim (skip_head y ((List.mem_cons.mp hy).resolve_left ya) hl nz eq.symm)
    by_cases ya : y = a
    · rw [if_neg xa,if_pos ya] at eq
      exact False.elim (skip_head x ((List.mem_cons.mp hx).resolve_left xa) hl nz eq)
    rw [if_neg xa,if_neg ya] at eq
    exact ih hl (fun b r e hr => nz (e.symm ▸ List.mem_cons_of_mem b hr))
      x ((List.mem_cons.mp hx).resolve_left xa) y ((List.mem_cons.mp hy).resolve_left ya) eq

theorem path_aux {l : List A} {z : A} {f : A → A} (clean : Apart l)
    (agrees : ∀ x, x ∈ l → f x = after l z x) :
    (∀ x, x ∈ l → Walk (Step f) x z) ∧
    (∀ x, x ∈ l → Walk (Step f) (first l z) x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := clean
    have jump : f a = first l z := by
      rw [agrees a (by simp),after,if_pos rfl]
    have w : Walk (Step f) a (first l z) := .one jump
    obtain ⟨toEnd,toEach⟩ := ih hl (by
      intro x hx
      have ne : x ≠ a := fun e => ha (e ▸ hx)
      rw [agrees x (List.mem_cons_of_mem _ hx),after,if_neg ne])
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · apply w.append
        cases l with
        | nil => exact .refl _
        | cons y t => exact toEnd y (by simp)
      · exact toEnd x h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact .refl _
      · exact w.append (toEach x h)

variable (e : Enum A) (z : A)
def next := after e.seq (first e.seq z)
def prev := back e.seq (next e z)

theorem inj : Injective (next e z) := by
  intro x y eq
  apply inj_aux (z := first e.seq z) e.clean _ x (e.every _) y (e.every _) eq
  intro a r h
  have hc := e.clean
  rw [h] at hc ⊢
  exact hc.1

theorem reach : AllReach (Step (next e z)) := by
  intro x y
  obtain ⟨r,s⟩ := path_aux (f := next e z) (z := first e.seq z) e.clean (fun _ _ => rfl)
  apply (r x (e.every x)).append
  have same : first e.seq (first e.seq z) = first e.seq z := by cases e.seq <;> rfl
  rw [same] at s
  exact s y (e.every y)

theorem onto (y : A) : next e z (prev e z y) = y := by
  apply inv
  have path := reach e z (next e z y) y
  generalize ex : next e z y = x at path
  generalize ey : y = t at path
  have all : ∀ u, (∃ v, v ∈ e.seq ∧ next e z v = u) →
      ∀ t, Walk (Step (next e z)) u t → ∃ v, v ∈ e.seq ∧ next e z v = t := by
    intro u init t h
    induction h with
    | refl => exact init
    | @cons a b _ edge _ ih => exact ih ⟨a,e.every a,edge⟩
  exact ey.symm ▸ all x ⟨y,e.every y,ex⟩ t path

theorem inverse (y : A) : prev e z (next e z y) = y :=
  inj e z (onto e z (next e z y))

theorem deranged (a b : A) (ne : a ≠ b) (v : A) : next e z v ≠ v := by
  intro hv
  have same (x : A) : x = v := by
    have p := reach e z v x
    exact propagate (P := fun t => t = v) (fun t h => h.symm ▸ hv) p rfl
  exact ne ((same a).trans (same b).symm)
end Ring

abbrev Other (r : A) := {x : A // x ≠ r}

variable [DecidableEq A] (r : A)
def remove : List A → List (Other r)
  | [] => []
  | x::t => if h : x = r then remove t else ⟨x,h⟩ :: remove t

theorem removed (l : List A) (x : Other r) : x ∈ remove r l ↔ x.val ∈ l := by
  induction l with
  | nil => simp [remove]
  | cons y t ih =>
    rw [remove]
    split
    · rename_i h
      simp [h,x.property,ih]
    · rw [List.mem_cons,ih,List.mem_cons]
      exact or_congr ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.eq eq⟩ Iff.rfl

def others (e : Enum A) : Enum (Other r) where
  seq := remove r e.seq
  every x := (removed r _ _).mpr (e.every _)
  clean := by
    have cl := e.clean
    generalize e.seq = l at cl ⊢
    induction l with
    | nil => trivial
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := cl
      rw [remove]
      split
      · exact ih hl
      · exact ⟨fun hm => ha ((removed r _ _).mp hm),ih hl⟩

def rootIso : Iso A (Option (Other r)) where
  to x := if h : x = r then none else some ⟨x,h⟩
  undo v := match v with
    | none => r
    | some x => x.val
  left x := by
    by_cases h : x = r <;> simp [h]
  right x := by
    cases x with
    | none => simp
    | some v => simp [v.property]

theorem at_root : (rootIso r).to r = none := by simp [rootIso]
theorem away_root {x : A} (h : x ≠ r) : (rootIso r).to x ≠ none := by simp [rootIso,h]

end ArcNet

