-- 将相邻同标签的横步压成一个顶点。若私有列费用至多二，压缩后不可能重复顶点。
import LoopAllReads
namespace LoopLock.Normal
open LoopLock.Sharp

def prepend (u : Int) : List Int → List Int
  | [] => [u]
  | i::xs => if u=i then i::xs else u::i::xs

def squash : List Int → List Int
  | [] => []
  | i::xs => prepend i (squash xs)

def apart (u : Int) : List Int → Prop
  | [] => True
  | i::_ => u≠i

def separated : List Int → Prop
  | [] => True
  | u::xs => apart u xs ∧ separated xs

theorem squash_head (i : Int) (xs : List Int) : ∃ ys, squash (i::xs) = i::ys := by
  rw [squash]
  cases squash xs with
  | nil => exact ⟨[],rfl⟩
  | cons j ys =>
    simp only [prepend]
    by_cases e : i=j
    · subst j; rw [if_pos rfl]; exact ⟨_,rfl⟩
    · rw [if_neg e]; exact ⟨_,rfl⟩

theorem squash_tail (xs : List Int) (i : Int) : ∃ ys, squash (xs++[i])=ys++[i] := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons j xs ih =>
    obtain ⟨ys,e⟩ := ih
    rw [List.cons_append,squash,e]
    cases ys with
    | nil =>
      simp only [List.nil_append,prepend]
      split
      · exact ⟨[],rfl⟩
      · exact ⟨[j],rfl⟩
    | cons k ys =>
      simp only [List.cons_append,prepend]
      split
      · exact ⟨k::ys,rfl⟩
      · exact ⟨j::k::ys,rfl⟩

theorem squash_mem {i : Int} {xs : List Int} : i ∈ squash xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [squash]
  | cons j xs ih =>
    rw [squash,List.mem_cons,←ih]
    cases squash xs with
    | nil => simp [prepend]
    | cons k ys =>
      by_cases e : j=k
      · subst k; simp [prepend]
      · simp [prepend,e]

theorem squash_sep (xs : List Int) : separated (squash xs) := by
  induction xs with
  | nil => exact True.intro
  | cons j xs ih =>
    rw [squash]
    cases e : squash xs with
    | nil => exact ⟨trivial,trivial⟩
    | cons i ys =>
      rw [e] at ih
      simp only [prepend]
      split
      · exact ih
      · next ne => exact ⟨ne,ih⟩

theorem squash_trip (x : Int → Int) (xs : List Int) (a : Int) :
    trip x a (squash xs)=trip x a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons j xs ih =>
    rw [squash,show trip x a (j::xs)=norm (a-x j)+trip x (x j) xs from rfl,←ih]
    cases squash xs with
    | nil => rfl
    | cons i ys =>
      simp only [prepend]
      split
      · next eq =>
        subst j
        rw [trip,trip]
        simp [norm]
      · rfl

def tagBit (u i : Int) : Int := if i=u then 1 else 0

theorem isolated_trip {xs : List Int} (sep : separated xs) (u : Int) {a : Int}
    (edge : a=0 ∨ (a=1 ∧ apart u xs)) :
    trip (tagBit u) a xs = norm a + 2*mass (tagBit u) xs := by
  induction xs generalizing a with
  | nil => simp [trip,mass]
  | cons i xs ih =>
    rw [trip,mass]
    by_cases h : i=u
    · subst i
      have z : a=0 := edge.resolve_right (fun v => v.2 rfl)
      subst a
      have t := ih sep.2 (a:=1) (Or.inr ⟨rfl,sep.1⟩)
      rw [show tagBit u u=1 by simp [tagBit],t]
      simp [norm]; omega
    · have t := ih sep.2 (a:=0) (Or.inl rfl)
      rw [show tagBit u i=0 by simp [tagBit,h],t]
      simp [norm]

theorem mass_positive {u : Int} {xs : List Int} (m : u ∈ xs) : 1≤mass (tagBit u) xs := by
  induction xs with
  | nil => simp at m
  | cons j xs ih =>
    rw [mass]
    by_cases h : j=u
    · subst j
      have t := mass_nonneg (tagBit u) xs
      rw [show norm (tagBit u u)=1 by simp [tagBit,norm]]; omega
    · have t := ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))
      rw [show norm (tagBit u j)=0 by simp [tagBit,h,norm]]
      omega

theorem private_distinct {xs : List Int}
    (small : ∀ u, u ∈ xs → mass (tagBit u) xs ≤ 1) : distinct xs := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    constructor
    · intro m
      have h := small i (List.mem_cons_self _ _)
      have t := mass_positive m
      rw [mass,show norm (tagBit i i)=1 by simp [tagBit,norm]] at h
      omega
    · apply ih
      intro u m
      have h := small u (List.mem_cons.mpr (Or.inr m))
      rw [mass] at h
      have t : 0≤norm (tagBit u i) := by unfold norm; split <;> omega
      omega

theorem squash_distinct {xs : List Int}
    (small : ∀ u, u ∈ xs → trip (tagBit u) 0 xs≤2) : distinct (squash xs) := by
  apply private_distinct
  intro u m
  have z := small u (squash_mem.mp m)
  rw [←squash_trip,isolated_trip (squash_sep xs) u (Or.inl rfl),show norm 0=0 by decide] at z
  omega

#print axioms squash_trip
#print axioms squash_distinct
end LoopLock.Normal
