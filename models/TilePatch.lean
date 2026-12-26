-- SPDX-License-Identifier: MIT
-- 一次连续替换用两侧保留的边数计量。前后空格轨迹均包括两端，因而保留一条边要保留两个格位。
import TileNeighborhood
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β p q : Pos n} {A B : Board n} {w u v : List (Pos n)} {H : Prop} {a b : Nat}

inductive Same {T : Type} : Nat → List T → List T → Prop where
  | none (s t) : Same 0 s t
  | next {k s t} (x : T) : Same k s t → Same (k+1) (x::s) (x::t)

def Change (β : Pos n) (k : Nat) (v u : List (Pos n)) :=
  ∃ a b : Nat, a+b≤v.length ∧ a+b≤u.length ∧
    v.length≤a+b+k ∧ u.length≤a+b+k ∧
    Same (a+1) (β::v) (β::u) ∧ Same (b+1) (β::v).reverse (β::u).reverse

theorem same_tail (s : Same (a+1) (β::v) (β::u)) : Same a v u := by
  cases s with
  | next _ t => exact t

theorem drop (h : Walk β A β (p::β::u) B β) : Walk β A β u B β := by
  cases h with
  | step _ _ t =>
    cases t with
    | step _ _ k => rwa [trade_back] at k

theorem upper_tail (h : Upper β (p::β::v)) : Upper β v :=
  fun x mem => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

theorem upper_reverse (eq : β::u=(β::v).reverse) (h : Upper β v) : Upper β u := by
  intro x mem
  rw [eq,back_mem] at mem
  exact h x mem

theorem Cut.no_fold (c : Cut β A w H)
    (ok : (Walk β A β (p::β::v) id β ∨ Walk β id β (p::β::v) A β))
    (len : (p::β::v).length≤w.length) (upper : Upper β (p::β::v)) : False := by
  have short : v.length<w.length := by simp only [List.length_cons] at len; omega
  rcases ok with h|h
  · exact c.cheaper ⟨β,drop h⟩ short (upper_tail upper)
  obtain ⟨r,rev,eq,_⟩ := (drop h).reverse
  have size := congrArg List.length eq
  simp only [List.length_cons,List.length_reverse] at size
  exact c.cheaper ⟨β,rev⟩ (by omega) (upper_reverse eq (upper_tail upper))

theorem begins {v₀ : Pos n} (c : Corner β) (av : Upper β (p::u)) (a : atSide true v₀)
    (step : Adj (emb β) (emb p)) : p=v₀ :=
  one_side (forced (i:=true) c step (av p (by simp))) a

theorem first_edge (ok : Walk β A β (p::u) B β) : Adj (emb β) (emb p) := by
  cases ok with
  | step _ e _ => exact e

theorem second_edge (ok : Walk β A β (p::q::u) B β) : Adj (emb p) (emb q) := by
  cases ok with
  | step _ _ h =>
    cases h with
    | step _ e _ => exact e

theorem Cut.overlap (c : Cut β A w H)
    (ok : Walk β A β v id β ∨ Walk β id β v A β)
    (len : v.length≤w.length) (upper : Upper β v)
    (shared : Same a v u) (tip : ∀ p, atSide true p → p∈β::u → Leaf β p β u) :
    a≤1 := by
  cases a with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ a =>
      cases shared with
      | next p rest =>
        cases rest with
        | next q _ =>
          have first := ok.elim (fun h => first_edge h) (fun h => first_edge h)
          have second := ok.elim (fun h => second_edge h) (fun h => second_edge h)
          have av := forced (i:=true) c.spec.corner first (upper p (by simp))
          have same := tip _ av (by simp) _ (by simp) second
          subst q
          exact False.elim (c.no_fold ok len upper)

#print axioms Cut.no_fold
#print axioms Cut.overlap
end TileNet.Plateau

