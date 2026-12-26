-- SPDX-License-Identifier: MIT
-- 逐子句把三文字析取转成正恰一真。变量可重复、自反或互补。
-- 选择第一个真文字得到可计算延拓，反向任意可行选择都能读回原赋值。
import BosboomCompile
namespace FormulaCompile
open Bosboom Bosboom.Three DirectedTRVB ArcNet Marked

abbrev Lit (A : Type) := A × Bool
abbrev CNF (A C : Type) := C → Three → Lit A

variable {A C : Type}

def flip (e : Lit A) : Lit A := (e.1,!e.2)
def val (x : A → Bool) (e : Lit A) := if e.2 then !(x e.1) else x e.1

theorem val_flip (x : A → Bool) (e : Lit A) : val x (flip e) = !(val x e) := by
  cases h : e.2 <;> simp [flip,val,h]

def TrueCNF (F : CNF A C) (x : A → Bool) :=
  ∀ j, (val x (F j a) || val x (F j b) || val x (F j c)) = true

-- 用互不交叠的类型给辅助量编号。标签 false、true 区分选择位与余量。
abbrev Atom (A C : Type) := Sum (Option Three) (Sum (Lit A) (Bool × C × Three))
abbrev Row (A C : Type) := Sum Three (Sum A (C × Option Three))

def zero (t : Three) : Atom A C := .inl (some t)
def one : Atom A C := .inl none
def lit (e : Lit A) : Atom A C := .inr (.inl e)
def flag (j : C) (t : Three) : Atom A C := .inr (.inr (false,j,t))
def slack (j : C) (t : Three) : Atom A C := .inr (.inr (true,j,t))

def row {T : Type} (x y z : T) : Three → T
  | a => x
  | b => y
  | c => z

def positive (F : CNF A C) : Formula (Atom A C) (Row A C)
  | .inl a => row one (zero a) (zero b)
  | .inl b => row one (zero b) (zero c)
  | .inl c => row one (zero a) (zero c)
  | .inr (.inl t) => row (lit (t,false)) (lit (t,true)) (zero a)
  | .inr (.inr (j,none)) => flag j
  | .inr (.inr (j,some t)) => row (flag j t) (lit (flip (F j t))) (slack j t)

theorem distinct (F : CNF A C) (r : Row A C) :
    let q := positive F r
    q a ≠ q b ∧ q a ≠ q c ∧ q b ≠ q c := by
  rcases r with (t|v|⟨j,_|t⟩)
  · cases t <;> simp [positive,row,one,zero]
  · simp [positive,row,lit,zero]
  · simp [positive,flag]
  · simp [positive,row,flag,lit,slack]

def first (f : Three → Bool) : Three → Bool
  | a => f a
  | b => !f a && f b
  | c => !f a && !f b && f c

def lift (F : CNF A C) (x : A → Bool) : Atom A C → Bool
  | .inl none => true
  | .inl (some _) => false
  | .inr (.inl e) => val x e
  | .inr (.inr (false,j,t)) => first (fun i => val x (F j i)) t
  | .inr (.inr (true,j,t)) => val x (F j t) && !(first (fun i => val x (F j i)) t)

def read (w : Atom A C → Bool) (x : A) := w (lit (x,false))

theorem roundtrip (F : CNF A C) (x : A → Bool) : read (lift F x) = x := rfl

theorem pick (f : Three → Bool) (h : (f a || f b || f c) = true) :
    E (first f a) (first f b) (first f c) := by
  unfold first
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp [E,ha,hb,hc] at h ⊢

theorem residual (f : Three → Bool) (t : Three) :
    E (first f t) (!(f t)) (f t && !(first f t)) := by
  cases t <;> cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
    simp [E,first,ha,hb,hc]

theorem forward {F : CNF A C} {x : A → Bool} (h : TrueCNF F x) :
    Sat (positive F) (lift F x) := by
  intro r
  rcases r with (t|v|⟨j,_|t⟩)
  · cases t <;> rfl
  · change E (x v) (!(x v)) false
    cases x v <;> decide
  · exact pick (fun i => val x (F j i)) (h j)
  · change E (first (fun i => val x (F j i)) t) (val x (flip (F j t))) _
    rw [val_flip]
    exact residual (fun i => val x (F j i)) t

theorem rails {F : CNF A C} {w : Atom A C → Bool} (h : Sat (positive F) w)
    (e : Lit A) : w (lit e) = val (read w) e := by
  have z : w (zero a) = false :=
    ((zeros (w one) (w (zero a)) (w (zero b)) (w (zero c))).mp
      ⟨h (.inl a),h (.inl b),h (.inl c)⟩).2.1
  obtain ⟨v,i⟩ := e
  cases i
  · rfl
  · have q : E (w (lit (v,false))) (w (lit (v,true))) (w (zero a)) :=
      h (.inr (.inl v))
    rw [z] at q
    exact (dual_rail _ _).mp q

theorem backward {F : CNF A C} {w : Atom A C → Bool} (h : Sat (positive F) w) :
    TrueCNF F (read w) := by
  intro j
  have check (i : Three) :
      E (w (flag j i)) (!(val (read w) (F j i))) (w (slack j i)) := by
    rw [←val_flip,←rails h]
    exact h (.inr (.inr (j,some i)))
  exact (clause _ _ _).mp
    ⟨w (flag j a),w (flag j b),w (flag j c),w (slack j a),w (slack j b),w (slack j c),
      h (.inr (.inr (j,none))),check a,check b,check c⟩

-- 为生成的有限类型提供枚举，实际构造器不需要枚举所有赋值。
def bools : Enum Bool where
  seq := [false,true]
  every i := by cases i <;> simp
  clean := by simp [Apart]
def three : Enum Three where
  seq := [a,b,c]
  every i := by cases i <;> simp
  clean := by simp [Apart]

def option (e : Enum A) : Enum (Option A) where
  seq := none :: e.seq.map some
  every := by
    intro v
    cases v with
    | none => simp
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,e.every _,rfl⟩)
  clean := ⟨by simp [List.mem_map],mapped e.clean (fun {_ _} => Option.some.inj)⟩

def sum (e : Enum A) (f : Enum C) : Enum (Sum A C) where
  seq := e.seq.map Sum.inl ++ f.seq.map Sum.inr
  every := by
    intro v
    rw [mem_plus]
    cases v with
    | inl x => exact Or.inl (List.mem_map.mpr ⟨x,e.every _,rfl⟩)
    | inr x => exact Or.inr (List.mem_map.mpr ⟨x,f.every _,rfl⟩)
  clean := by
    refine apart_join (mapped e.clean (fun {_ _} => Sum.inl.inj))
      (mapped f.clean (fun {_ _} => Sum.inr.inj)) ?_
    intro v h t
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,eq⟩ := List.mem_map.mp t
    cases eq

def prod (e : Enum A) (f : Enum C) : Enum (A × C) where
  seq := gather (fun x => f.seq.map (Prod.mk x)) e.seq
  every t := mem_gather.mpr ⟨t.1,e.every _,List.mem_map.mpr ⟨t.2,f.every _,rfl⟩⟩
  clean := by
    refine apart_gather e.clean (fun p => some p.1) ?_ ?_
    · intro x
      exact mapped f.clean (fun {_ _} h => (Prod.mk.inj h).2)
    · intro x a h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl

def atoms (e : Enum A) (f : Enum C) : Enum (Atom A C) :=
  sum (option three) (sum (prod e bools) (prod bools (prod f three)))

def rows (e : Enum A) (f : Enum C) : Enum (Row A C) :=
  sum three (sum e (prod f (option three)))

theorem prod_size (e : Enum A) (f : Enum C) :
    (prod e f).seq.length = f.seq.length * e.seq.length :=
  len_gather _ (fun _ => List.length_map _ _)

theorem sizes (e : Enum A) (f : Enum C) :
    (atoms e f).seq.length = 4 + 2*e.seq.length + 6*f.seq.length ∧
    (rows e f).seq.length = 3 + e.seq.length + 4*f.seq.length := by
  simp only [atoms,rows,sum,List.length_append,List.length_map,prod_size]
  simp only [option,three,bools,List.length_cons,List.length_nil,List.length_map]
  omega

end FormulaCompile

