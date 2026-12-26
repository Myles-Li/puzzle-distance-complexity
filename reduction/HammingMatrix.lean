-- SPDX-License-Identifier: MIT
import HammingCounter

/-! 把给定的有界费用图编成实际多数码公式。额外行只在存在见证中使用，
    零费用时仍合法，所有混合串都允许。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {J : Type} {n m k s : Nat}

/-- 费用图允许把若干局部门作为新增证书，z 必须正好等于该可行证书的费用串。 -/
abbrev CostGraph (n m : Nat) (J : Type) := Form (Sum (Fin n) (Sum (Fin m) J))
def Represents (f : CostGraph n m J) (H : Bits n → (J → Bool) → Prop)
    (cost : Bits n → (J → Bool) → Nat) :=
  ∀ x z y, eval (labels x (labels z y)) f=true ↔ H x y ∧ z=unary m (cost x y)

/-- 也可以直接给可行性公式和每一位费用公式。 -/
def graphForm (f : Statement n J) (c : Fin m → Statement n J) : CostGraph n m J :=
  let lift := bothMap id (Sum.inr : J → Sum (Fin m) J)
  yes (f.rename lift) (each (fun i => equal (atom (.inr (.inl i))) ((c i).rename lift)))

theorem graph_eval (f : Statement n J) (c : Fin m → Statement n J)
    (cost : Bits n → (J → Bool) → Nat)
    (ok : ∀ x y, Holds f x y → ∀ i, eval (labels x y) (c i)=unary m (cost x y) i) :
    Represents (graphForm f c) (Holds f) cost := by
  intro x z y
  have e : (fun i => labels x (labels z y) (bothMap id Sum.inr i))=labels x y := by
    funext i
    cases i <;> rfl
  simp only [graphForm,Holds,eval_yes,Bool.and_eq_true,each_eval,eval_equal,eval_atom,
      rename_eval,e,leftVal,rightVal,beq_iff_eq]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨h,funext (fun i => (t i).trans (ok x y h i))⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,fun i => (ok x y h i).symm⟩

theorem graph_size (f : Statement n J) (c : Fin m → Statement n J)
    (small : ∀ i, (c i).size≤k) : (graphForm f c).size≤f.size+m*(k+3)+2 := by
  let lift := bothMap (@id (Fin n)) (Sum.inr : J → Sum (Fin m) J)
  let b : Fin m → CostGraph n m J :=
    fun i => equal (atom (.inr (.inl i))) ((c i).rename lift)
  have h := each_size (k:=k+2) b (fun i => by
    simp only [b,equal,size,rename_size]
    have := small i
    omega)
  change (f.rename lift).size+(each b).size+1≤_
  rw [rename_size]
  change (each b).size≤m*(k+3)+1 at h
  omega

abbrev Row (m : Nat) := 2*m+1
abbrev Aux (n m : Nat) := Fin n × Fin (Row m+1) × Fin (m+1)
abbrev Extra (n m : Nat) (J : Type) := Sum J (Aux n m)
abbrev Signal (n m : Nat) (J : Type) := Sum (Fin (InputSize n m)) (Extra n m J)
abbrev ExtraSize (n m k : Nat) := k+(m+1)*(Row m+1)*n

def extraIdx (n m : Nat) (a : Indexing J k) :
    Indexing (Extra n m J) (ExtraSize n m k) :=
  a.sum ((Indexing.fin n).prod ((Indexing.fin (Row m+1)).prod (Indexing.fin (m+1))))

def blockWord (n m : Nat) (q : Bits (InputSize n m)) : Wide n m :=
  unflatten (Row m) n (headPart (Width n m) m q)

def xWire (i : Fin n) (j : Fin (Row m)) : Signal n m J :=
  .inl (leftIdx m (component (Row m) n i j))

def auxWire (i : Fin n) (t : Fin (Row m+1)) (j : Fin (m+1)) : Signal n m J :=
  .inr (.inr (i,t,j))

def liftWire : Sum (Fin n) (Sum (Fin m) J) → Signal n m J
  | .inl i => auxWire i 0 (Fin.last m)
  | .inr (.inl j) => .inl (rightIdx (Width n m) j)
  | .inr (.inr u) => .inr (.inl u)

def rowsForm (n m : Nat) (J : Type) : Form (Signal n m J) :=
  each (fun i : Fin n => checkTrace m (xWire i) (auxWire i))

def matrixForm (f : CostGraph n m J) : Statement (InputSize n m) (Extra n m J) :=
  yes (rowsForm n m J) (f.rename liftWire)

def extendRows (q : Bits (InputSize n m)) (y : J → Bool) : Extra n m J → Bool
  | .inl j => y j
  | .inr (i,t,a) => counter m (blockWord n m q i) t a

def readExtra (w : Extra n m J → Bool) (j : J) := w (.inl j)

theorem rowsExact (q : Bits (InputSize n m)) (w : Extra n m J → Bool) :
    Holds (rowsForm n m J) q w ↔
      ∀ i t a, w (.inr (i,t,a))=counter m (blockWord n m q i) t a := by
  have row (i : Fin n) :
      (fun j => labels q w (xWire i j))=blockWord n m q i := by
    funext j
    exact (component_read (Row m) n (headPart (Width n m) m q) i j).symm
  simp only [Holds,rowsForm,each_eval,checkTrace_iff,row]
  exact ⟨fun h i t a => congrFun (congrFun (h i) t) a,
         fun h i => funext fun t => funext fun a => h i t a⟩

theorem wireExact (q : Bits (InputSize n m)) (w : Extra n m J → Bool)
    (h : Holds (rowsForm n m J) q w) :
    (fun v => labels q w (liftWire v)) =
    labels (decoded n m q) (labels (tailPart (Width n m) m q) (readExtra w)) := by
  funext i
  cases i with
  | inl i =>
    exact ((rowsExact _ _).mp h i 0 (Fin.last m)).trans
      (counter_majority m (blockWord n m q i))
  | inr j => cases j <;> rfl

variable {H : Bits n → (J → Bool) → Prop} {cost : Bits n → (J → Bool) → Nat}
         {f : CostGraph n m J}

theorem matrixForm_eval (g : Represents f H cost)
    (q : Bits (InputSize n m)) (w : Extra n m J → Bool) :
    Holds (matrixForm f) q w ↔
      Holds (rowsForm n m J) q w ∧ matrix m H cost q (readExtra w) := by
  simp only [Holds,matrixForm,eval_yes,Bool.and_eq_true,rename_eval]
  constructor
  · rintro ⟨h,v⟩
    rw [wireExact _ _ h] at v
    exact ⟨h,(g _ _ _).mp v⟩
  rintro ⟨h,v⟩
  rw [wireExact _ _ h]
  exact ⟨h,(g _ _ _).mpr v⟩

def matrixChange (g : Represents f H cost) :
    Change (matrix m H cost) (Holds (matrixForm f)) where
  expand := extendRows
  project _ := readExtra
  good _ _ t :=
    (matrixForm_eval g _ _).mpr ⟨(rowsExact _ _).mpr (fun _ _ _ => rfl),t⟩
  sound q w h := ((matrixForm_eval g q w).mp h).2

abbrev MatrixOverhead (n m : Nat) := n*(CounterSize (Row m) m+1)+2

theorem matrixForm_size (f : CostGraph n m J) :
    (matrixForm f).size ≤ f.size + MatrixOverhead n m := by
  have r := each_size (fun i : Fin n => checkTrace m (xWire (J:=J) i) (auxWire i))
    (fun _ => checkTrace_size _ _)
  change (rowsForm n m J).size≤n*(CounterSize (Row m) m+1)+1 at r
  change (rowsForm n m J).size+(f.rename liftWire).size+1≤_
  rw [rename_size]
  unfold MatrixOverhead
  omega

def matrixNet (a : Indexing J k) (f : CostGraph n m J) :
    Statement (InputSize n m) (Fin (ExtraSize n m k)) :=
  (extraIdx n m a).renamed (matrixForm f)

def netChange (a : Indexing J k) (g : Represents f H cost) :
    Change (matrix m H cost) (Holds (matrixNet a f)) :=
  (matrixChange g).comp ((extraIdx n m a).reindex (matrixForm f))

theorem matrixNet_size (a : Indexing J k) (f : CostGraph n m J) :
    (matrixNet a f).size ≤ f.size + MatrixOverhead n m := by
  rw [matrixNet,Indexing.renamed,rename_size]
  exact matrixForm_size f

#print axioms graph_eval
#print axioms graph_size
#print axioms rowsExact
#print axioms wireExact
#print axioms matrixForm_eval
#print axioms netChange
#print axioms matrixNet_size
end PuzzleLogic
