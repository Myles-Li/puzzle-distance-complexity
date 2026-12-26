-- SPDX-License-Identifier: MIT
-- 在任意分层电路上增一保底输入 z 和一个与门，实现 z ∨ d。
-- 取 z=true 可直接计算基准证书，取 z=false 的树当且仅当原电路有解。
import CircuitTree
namespace AIG.Guard
open FormulaCompile DirectedTRVB ArcNet

variable {I G B : Type} {d : Circuit I G}

def wire : Wire I G → Wire (Option I) (Option G)
  | .inl i => .inl (some i)
  | .inr g => .inr (some g)

def bit (e : Bit I G) : Bit (Option I) (Option G) := (wire e.1,e.2)

def circuit (d : Circuit I G) : Circuit (Option I) (Option G) where
  left := fun
    | none => (.inl none,true)
    | some g => bit (d.left g)
  right := fun
    | none => flip (bit d.output)
    | some g => bit (d.right g)
  output := (.inr none,true)

def level (l : Layers d) : Option G → Nat
  | none => l.depth
  | some g => l.level g

theorem height_wire (l : Layers d) (x : Wire I G) :
    height (level l) (wire x) = height l.level x := by cases x <;> rfl

def layers (l : Layers d) : Layers (circuit d) where
  level := level l
  depth := l.depth + 1
  limit := by
    intro g
    cases g with
    | none => exact Nat.lt_succ_self _
    | some g => exact Nat.lt_trans (l.limit g) (Nat.lt_succ_self _)
  first := by
    intro g
    cases g with
    | none => exact Nat.zero_le _
    | some g => exact Nat.le_trans (Nat.le_of_eq (height_wire l _)) (l.first g)
  second := by
    intro g
    cases g with
    | some g => exact Nat.le_trans (Nat.le_of_eq (height_wire l _)) (l.second g)
    | none =>
      change height (level l) (wire d.output.1) ≤ l.depth
      rw [height_wire]
      cases d.output.1 with
      | inl => exact Nat.zero_le _
      | inr g => exact l.limit g

def extend (z : Bool) (x : I → Bool) : Option I → Bool
  | none => z
  | some i => x i

def restrict (x : Option I → Bool) (i : I) := x (some i)

def state (l : Layers d) (x : Option I → Bool) : Wire (Option I) (Option G) → Bool
  | .inl i => x i
  | .inr none => !(x none) && !(eval l (restrict x))
  | .inr (some g) => assignment l (restrict x) (.inr g)

theorem wire_state (l : Layers d) (x : Option I → Bool) (a : Wire I G) :
    state l x (wire a) = assignment l (restrict x) a := by
  cases a with
  | inl i => simp [wire,state,assignment,valueAt,restrict]
  | inr g => rfl

theorem bit_state (l : Layers d) (x : Option I → Bool) (a : Bit I G) :
    val (state l x) (bit a) = val (assignment l (restrict x)) a := by
  simp [bit,val,wire_state]

theorem good (l : Layers d) (x : Option I → Bool) : GateOK (circuit d) (state l x) := by
  intro g
  cases g with
  | none =>
    change (!(x none) && !(eval l (restrict x))) =
      (!(x none) && val (state l x) (flip (bit d.output)))
    rw [val_flip,bit_state]
    rfl
  | some g =>
    change assignment l (restrict x) (.inr g) =
      (val (state l x) (bit (d.left g)) && val (state l x) (bit (d.right g)))
    rw [bit_state,bit_state]
    exact computes l _ g

theorem evaluates (l : Layers d) (x : Option I → Bool) :
    eval (layers l) x = (x none || eval l (restrict x)) := by
  have h : assignment (layers l) x = state l x := AIG.unique _ _ (good l x)
  rw [eval,h]
  change (!(!(x none) && !(eval l (restrict x)))) = _
  cases x none <;> cases eval l (restrict x) <;> rfl

theorem easy (l : Layers d) (x : I → Bool) : eval (layers l) (extend true x) = true := by
  rw [evaluates]
  rfl

theorem hard (l : Layers d) :
    (∃ x, eval (layers l) x = true ∧ x none = false) ↔ ∃ y, eval l y = true := by
  constructor
  · rintro ⟨x,h,h0⟩
    rw [evaluates,h0] at h
    exact ⟨_,h⟩
  · rintro ⟨y,hy⟩
    exact ⟨extend false y,(evaluates l _).trans hy,rfl⟩

variable [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {is : Enum I} {gs : Enum G} {f : Network B}
    {φ : Vertex (Option I) (Option G) → B}

abbrev Plan (d : Circuit I G) (is : Enum I) (gs : Enum G)
    (f : Network B) (φ : Vertex (Option I) (Option G) → B) :=
  Program (circuit d) (option is) (option gs) f φ

theorem cheap (l : Layers d) (p : Plan d is gs f φ) (cost : Nat → Nat) :
    (∃ y, eval l y = true) ↔ ∃ vs, model p none cost false vs :=
  (hard l).symm.trans (branch_only (layers l) p none cost false)

theorem baseline (l : Layers d) (p : Plan d is gs f φ) (cost : Nat → Nat)
    (y : I → Bool) :
    model p none cost true (witness (layers l) p none cost (extend true y)) :=
  (witness_ok (layers l) p none cost (easy l y)).1

end AIG.Guard

