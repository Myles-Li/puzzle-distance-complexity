-- SPDX-License-Identifier: MIT
-- 带边反相的二输入与门网络。按深度同步求值，证明确切满足性及保留全部输入位。
import PositiveCNF
namespace AIG
open FormulaCompile Bosboom Three DirectedTRVB

abbrev Wire (I G : Type) := Sum I G
abbrev Bit (I G : Type) := Lit (Wire I G)

structure Circuit (I G : Type) where
  left : G → Bit I G
  right : G → Bit I G
  output : Bit I G

variable {I G : Type} (d : Circuit I G)

def height (level : G → Nat) : Wire I G → Nat
  | .inl _ => 0
  | .inr g => level g + 1

structure Layers (d : Circuit I G) where
  level : G → Nat
  depth : Nat
  limit : ∀ g, level g < depth
  first : ∀ g, height level (d.left g).1 ≤ level g
  second : ∀ g, height level (d.right g).1 ≤ level g

def GateOK (w : Wire I G → Bool) :=
  ∀ g, w (.inr g) = (val w (d.left g) && val w (d.right g))

def valueAt (input : I → Bool) : Nat → Wire I G → Bool
  | _,.inl i => input i
  | 0,.inr _ => false
  | n+1,.inr g =>
    val (valueAt input n) (d.left g) && val (valueAt input n) (d.right g)

theorem wire_eq {x y : Wire I G → Bool} (b : Bit I G) (h : x b.1 = y b.1) :
    val x b = val y b := by unfold val; rw [h]

variable {d} (l : Layers d)

def assignment (x : I → Bool) := valueAt d x l.depth
def eval (x : I → Bool) := val (assignment l x) d.output

theorem settle (x : I → Bool) (n m : Nat) (v : Wire I G) (enough : height l.level v ≤ n)
    (later : n ≤ m) : valueAt d x n v = valueAt d x m v := by
  induction n generalizing m v with
  | zero =>
    cases v with
    | inl => simp [valueAt]
    | inr => simp [height] at enough
  | succ n ih =>
    cases v with
    | inl => simp [valueAt]
    | inr g =>
      cases m with
      | zero => omega
      | succ m =>
        have left := l.first g
        have right := l.second g
        simp only [height] at enough
        rw [valueAt,valueAt,wire_eq (d.left g)
          (ih m _ (by omega) (by omega)),wire_eq (d.right g)
          (ih m _ (by omega) (by omega))]

theorem computes (x : I → Bool) : GateOK d (assignment l x) := by
  intro g
  have h := l.limit g
  have e := settle l x l.depth (l.depth+1) (.inr g) (by simp only [height]; omega) (by omega)
  exact e

theorem unique (w : Wire I G → Bool) (ok : GateOK d w) :
    assignment l (fun i => w (.inl i)) = w := by
  let x := fun i => w (.inl i)
  have step (n : Nat) (v : Wire I G) (s : height l.level v ≤ n) :
      valueAt d x n v = w v := by
    induction n generalizing v with
    | zero =>
      cases v with
      | inl => rfl
      | inr => simp [height] at s
    | succ n ih =>
      cases v with
      | inl => rfl
      | inr g =>
        have a := l.first g
        have b := l.second g
        simp only [height] at s
        rw [valueAt,ok g,wire_eq (d.left g) (ih _ (by omega)),
          wire_eq (d.right g) (ih _ (by omega))]
  funext v
  apply step
  cases v with
  | inl => simp [height]
  | inr g => exact l.limit g

abbrev Clause (G : Type) := Option (G × Three)
def gate (g : G) : Bit I G := (.inr g,false)

def cnf (d : Circuit I G) : CNF (Wire I G) (Clause G)
  | none => fun _ => d.output
  | some (g,a) => row (flip (d.left g)) (flip (d.right g)) (gate g)
  | some (g,b) => row (d.left g) (flip (gate g)) (flip (gate g))
  | some (g,c) => row (d.right g) (flip (gate g)) (flip (gate g))

theorem and_table : ∀ x y z : Bool,
    (((!x || !y || z) = true) ∧ ((x || !z || !z) = true) ∧ ((y || !z || !z) = true)) ↔
      z = (x && y) := by decide

theorem gate_val (w : Wire I G → Bool) (g : G) : val w (gate g) = w (.inr g) := rfl

theorem cnf_iff (d : Circuit I G) (w : Wire I G → Bool) :
    TrueCNF (cnf d) w ↔ GateOK d w ∧ val w d.output = true := by
  constructor
  · intro h
    refine ⟨?_,by simpa [cnf] using h none⟩
    intro g
    apply (and_table _ _ _).mp
    have h₀ := h (some (g,a))
    have h₁ := h (some (g,b))
    have h₂ := h (some (g,c))
    simp only [cnf,row,val_flip,gate_val] at h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  · rintro ⟨h,hout⟩ j
    cases j with
    | none => simp [cnf,hout]
    | some pair =>
      obtain ⟨g,i⟩ := pair
      obtain ⟨a,b,c⟩ := (and_table _ _ _).mpr (h g)
      cases i <;> simp only [cnf,row,val_flip,gate_val]
      · exact a
      · exact b
      · exact c

abbrev Signal (I G : Type) := Atom (Wire I G) (Clause G)
abbrev Constraint (I G : Type) := Row (Wire I G) (Clause G)
def formula (d : Circuit I G) := positive (cnf d)
def raw (i : I) : Signal I G := lit (.inl i,false)
def liftInputs (x : I → Bool) := FormulaCompile.lift (cnf d) (assignment l x)
def readInputs (w : Signal I G → Bool) (i : I) := w (raw i)

theorem input_inj : Marked.Injective (@raw I G) := by
  intro i j h
  simpa [raw,lit] using h

theorem untouched (x : I → Bool) : readInputs (liftInputs l x) = x := by
  funext i
  change valueAt d x l.depth (.inl i) = x i
  rw [valueAt]

theorem completeness {x : I → Bool} (h : eval l x = true) :
    Sat (formula d) (liftInputs l x) :=
  FormulaCompile.forward ((cnf_iff d _).mpr ⟨computes l x,h⟩)

theorem soundness {w : Signal I G → Bool} (h : Sat (formula d) w) :
    eval l (readInputs w) = true := by
  obtain ⟨ok,out⟩ := (cnf_iff d _).mp (FormulaCompile.backward h)
  have same : assignment l (readInputs w) = FormulaCompile.read w := unique l _ ok
  rw [eval,same]
  exact out

def clauses (gs : Enum G) := option (prod gs three)
def signals (is : Enum I) (gs : Enum G) := atoms (sum is gs) (clauses gs)
def constraints (is : Enum I) (gs : Enum G) := rows (sum is gs) (clauses gs)
def first : Constraint I G := .inl a

theorem sizes (is : Enum I) (gs : Enum G) :
    (signals is gs).seq.length = 10 + 2*is.seq.length + 20*gs.seq.length ∧
    (constraints is gs).seq.length = 7 + is.seq.length + 13*gs.seq.length := by
  have h := FormulaCompile.sizes (sum is gs) (clauses gs)
  unfold signals constraints
  simp only [sum,List.length_append,List.length_map,clauses,option,List.length_cons,
    prod_size,three,List.length_nil] at h ⊢
  omega

end AIG

