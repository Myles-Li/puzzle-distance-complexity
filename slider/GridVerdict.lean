-- SPDX-License-Identifier: MIT
import GridVote

/-!
任意带共享线的布尔后处理，不需额外总性或唯一性假设。
取原输出和否定输出各一份，按声称的方向选择相应的验证公式。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {I : Type} {m q a : Nat}

def opposite : {I : Type} → Logic I → Logic I
  | _,.out f => .out (neg f)
  | _,.bind f t => .bind f (opposite t)

theorem opposite_run (c : Logic I) (v : I → Bool) :
    (opposite c).run v = !(c.run v) := by
  induction c with
  | out f => exact eval_neg _ _
  | bind f _ ih => exact ih _

theorem opposite_cost (c : Logic I) :
    (opposite c).wireCount=c.wireCount ∧ (opposite c).treeCost=c.treeCost+2 := by
  induction c with
  | out f => simp [opposite,Logic.wireCount,Logic.treeCost,neg,size,Nat.add_assoc]
  | bind f t ih =>
    simp only [opposite,Logic.wireCount,Logic.treeCost,ih.1,ih.2,Nat.add_assoc,and_self]

abbrev Process (m q : Nat) := Logic (Fin (m+q))
abbrev Extra (c : Logic I) := c.wireCount+(opposite c).wireCount

def post (m q : Nat) (c : Process m q) : Source m q (Extra c) :=
  let on := atom none
  let yesSide := c.flat.rename (fun j => some (bothMap id (leftIdx (opposite c).wireCount) j))
  let noSide := (opposite c).flat.rename (fun j => some (bothMap id (rightIdx c.wireCount) j))
  either (yes on yesSide) (yes (neg on) noSide)

theorem post_size (c : Process m q) :
    (post m q c).size=2*(c.treeCost+3*c.wireCount)+9 := by
  simp only [post,either,yes,neg,size,rename_size,Logic.flat_size,(opposite_cost c).1,
    (opposite_cost c).2]
  omega

theorem post_eval (c : Process m q) (x : Bits m) (u : Bits q) (b : Bool)
    (v : Bits c.wireCount) (w : Bits (opposite c).wireCount) :
    check (post m q c) x u b (cat v w) ↔
      b=c.run (cat x u) ∧ (if b then v=c.wires (cat x u) else w=(opposite c).wires (cat x u)) := by
  let e := rawInput b (cat x u) (cat v w)
  have h1 : (fun j => e (some (bothMap id (leftIdx (opposite c).wireCount) j))) =
      labels (cat x u) v := by
    funext j
    cases j with
    | inl => rfl
    | inr => exact catL _ _ _
  have h2 : (fun j => e (some (bothMap id (rightIdx c.wireCount) j))) =
      labels (cat x u) w := by
    funext j
    cases j with
    | inl => rfl
    | inr => exact catR _ _ _
  have eq : e none=b := rfl
  change eval e (post m q c)=true ↔ _
  simp only [post,eval_yes,eval_either,eval_neg,eval_atom,eq,Bool.or_eq_true,
    Bool.and_eq_true,rename_eval,h1,h2,Logic.flat_eval,opposite_run]
  cases b <;> cases c.run (cat x u) <;> simp

#print axioms opposite_cost
#print axioms post_size
#print axioms post_eval

theorem computed_bit (c : Process m q) (x : Bits m) (u : Bits q) (b : Bool)
    (w : Bits (Extra c)) (ok : check (post m q c) x u b w) : b=c.run (cat x u) := by
  rw [←cat_both c.wireCount (opposite c).wireCount w] at ok
  exact ((post_eval _ _ _ _ _ _).mp ok).1

theorem output_exists (c : Process m q) (x : Bits m) (u : Bits q) :
    ∃ y, check (post m q c) x u (c.run (cat x u)) y := by
  refine ⟨cat (c.wires (cat x u)) ((opposite c).wires (cat x u)),?_⟩
  exact (post_eval _ _ _ _ _ _).mpr ⟨rfl,by split <;> rfl⟩

theorem determined (c : Process m q) : Determined m q _ (post m q c) := by
  constructor
  · exact fun x u => ⟨_,output_exists c x u⟩
  intro x u b y i z ok good
  exact (computed_bit _ _ _ _ _ ok).trans (computed_bit _ _ _ _ _ good).symm

def accepts (t : ListOf m q a) (c : Process m q) (x : Bits m) :=
  ∃ u, (∀ i, u i=false ↔ ∃ y, Holds (t i) x y) ∧ c.run (cat x u)=true

theorem semantics (t : ListOf m q a) (c : Process m q) :
    Outcome t (post m q c) = accepts t c := by
  funext x
  apply propext
  constructor
  · rintro ⟨u,h,y,ok⟩
    exact ⟨u,h,(computed_bit _ _ _ _ _ ok).symm⟩
  rintro ⟨u,h,yes⟩
  exact ⟨u,h,yes ▸ output_exists c x u⟩

def result (t : ListOf m q a) (c : Process m q) := panel t (post m q c)

theorem correct (t : ListOf m q a) (c : Process m q) :
    let d := result t c
    d.Legal (width m q) ∧ (∀ A, d.fill A → ∃ i, Via d.blank A i ∧ Must d.blank A i) ∧
    (∀ k, (tally d Via k ↔ Number (accepts t c) k) ∧
      (tally d Must k ↔ Number (accepts t c) k)) := by
  have h := compiled t (post m q c) (determined _)
  rw [←semantics]
  exact ⟨h.1,h.2.2⟩

#print axioms determined
#print axioms semantics
#print axioms result
#print axioms correct

end Grid.Census
