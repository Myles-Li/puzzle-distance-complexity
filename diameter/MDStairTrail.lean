-- SPDX-License-Identifier: MIT
-- 统一使用含起点、不含终点的半开路径。相邻两条路径直接拼接，无需删除拐点。
import MDStair
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
namespace Grid
variable {A : Type} {p q r : Pos} {xs ys : List Pos}

def Trail (p : Pos) : List Pos → Pos → Prop
  | [],q => p=q
  | x::xs,q => p=x ∧ Chain x xs q

theorem attach (x : Chain p xs q) (y : Trail q ys r) : Chain p (xs++ys) r := by
  induction xs generalizing p with
  | nil =>
    cases ys with
    | nil => exact (show q=r from y) ▸ x
    | cons v l => exact ⟨(show q=v from y.1) ▸ (show Adj p q from x), y.2⟩
  | cons v l ih => exact ⟨x.1, ih x.2⟩

theorem Trail.join (x : Trail p xs q) (y : Trail q ys r) : Trail p (xs++ys) r := by
  cases xs with
  | nil => exact (show p=q from x).symm ▸ y
  | cons v l => exact ⟨x.1,attach x.2 y⟩

theorem memJoin {z : A} {l r : List A} : z∈l++r ↔ z∈l ∨ z∈r := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem cleanJoin {l r : List A} (a : Distinct l) (b : Distinct r)
    (apart : ∀ z∈l, z∉r) : Distinct (l++r) := by
  induction l with
  | nil => exact b
  | cons x l ih =>
    exact ⟨fun m => (memJoin.mp m).elim a.1 (apart x (by simp)),
      ih a.2 (fun _ h => apart _ (List.mem_cons_of_mem _ h))⟩

def run (f : Nat → Pos) : Nat → List Pos
  | 0 => []
  | n+1 => f 0 :: run (fun j => f (j+1)) n

theorem run_length (f : Nat → Pos) (n : Nat) : (run f n).length=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [run,List.length_cons,ih]

theorem run_last (f : Nat → Pos) (n : Nat) : run f (n+1)=run f n ++ [f n] := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [run,ih]
    rfl

theorem run_mem {f : Nat → Pos} {n : Nat} : p ∈ run f n ↔ ∃ i, i<n ∧ p=f i := by
  induction n generalizing f with
  | zero => simp [run]; intro; omega
  | succ n ih =>
    rw [run,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,lt,h⟩)
      · exact ⟨0,by omega,h⟩
      exact ⟨i+1,by omega,h⟩
    rintro ⟨i,lt,e⟩
    cases i with
    | zero => exact .inl e
    | succ i => exact .inr ⟨i,by omega,e⟩

theorem run_clean (f : Nat → Pos) (one : ∀ i j, f i=f j → i=j) (n : Nat) :
    Distinct (run f n) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,ih _ (fun i j e => Nat.succ.inj (one _ _ e))⟩
    intro bad
    obtain ⟨i,_,e⟩ := run_mem.mp bad
    have u := one 0 (i+1) e
    omega

theorem run_trail (f : Nat → Pos) (a : ∀ i, Adj (f i) (f (i+1))) (n : Nat) :
    Trail (f 0) (run f n) (f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_last]
    exact ih.join (show Trail (f n) [f n] (f (n+1)) from ⟨rfl,a n⟩)

end Grid
end MDStair
