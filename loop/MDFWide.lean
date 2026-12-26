-- SPDX-License-Identifier: MIT
-- 每项记录一个非根输入端口，根起点和终点分别由 none 表示。
import MDFNet
import MDScene
namespace MDFlow
open MDScene Port
abbrev Mark (T C X : Type) := Sum (Port T C) (X × Bool)
variable {T C X : Type} {w : Wire T C}

def wideOut (ρ : T → Bool) : Mark T C X → Mark T C X
  | Sum.inl i => Sum.inl (out ρ i)
  | Sum.inr x => Sum.inr x

theorem wideOut_twice (ρ : T → Bool) (p : Mark T C X) : wideOut ρ (wideOut ρ p)=p := by
  cases p with
  | inl i => simp [wideOut,out_twice]
  | inr x => rfl

inductive WideRun (next : Wide T C X → Wide T C X) (ρ : T → Bool) :
    Wide T C X → List (Mark T C X) → Prop where
  | stop {p} (finish : next p=none) : WideRun next ρ p []
  | step {p i xs} (entry : next p=some i)
      (tail : WideRun next ρ (some (wideOut ρ i)) xs) : WideRun next ρ p (i::xs)

structure WideValid (s : Split w X) (ρ : T → Bool) (xs : List (Mark T C X)) : Prop where
  route : WideRun s.next ρ none xs
  clean : Fresh xs
  every : ∀ i, i∈xs
  call : ∀ t, Before (Sum.inl (tap t (ρ t))) (Sum.inl (back t)) xs
  test : ∀ c, Before (Sum.inl (clock c false)) (Sum.inl (clock c true)) xs

def WidePossible (s : Split w X) (guard : T) (b : Bool) : Prop :=
  ∃ ρ xs, WideValid s ρ xs ∧ ρ guard=b

def erase : List (Mark T C X) → List (Port T C)
  | [] => []
  | Sum.inl i :: xs => i :: erase xs
  | Sum.inr _ :: xs => erase xs

def inflate (s : Split w X) (ρ : T → Bool) (p : Base T C) :
    List (Port T C) → List (Mark T C X)
  | [] => (s.via p).map Sum.inr
  | i :: xs => (s.via p).map Sum.inr ++ Sum.inl i :: inflate s ρ (some (out ρ i)) xs

def widen (s : Split w X) (ρ : T → Bool) := inflate s ρ none

end MDFlow
