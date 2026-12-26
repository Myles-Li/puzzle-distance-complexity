-- SPDX-License-Identifier: MIT
-- 一条原导线切成若干段。每段至少有两个格，相邻的两段间记一次交叉口穿越。
import MDColumns
namespace MDGrid
open MDScene DirectedTRVB
variable {T C X Y : Type}

theorem mem_cat {A : Type} {x : A} {l r : List A} :
    x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := mem_plus

theorem fresh_cat {A : Type} {l r : List A} : Fresh (l ++ r) ↔
    Fresh l ∧ Fresh r ∧ ∀ x ∈ l, x ∉ r := by
  induction l with
  | nil => simp [Fresh]
  | cons x l ih =>
    change (x ∉ l ++ r ∧ Fresh (l ++ r)) ↔ _
    rw [ih,mem_cat]
    constructor
    · rintro ⟨h,a,b,c⟩
      exact ⟨⟨fun m => h (.inl m),a⟩,b,fun y m => (List.mem_cons.mp m).elim
        (fun e z => h (.inr (e ▸ z))) (c y)⟩
    rintro ⟨⟨h,a⟩,b,c⟩
    exact ⟨fun z => z.elim h (c x (by simp)),a,b,fun y m => c y (List.mem_cons_of_mem _ m)⟩

theorem chain_split {A : Type} {R : A → A → Prop} {x y z : A} {l r : List A} :
    chain R x (l ++ y::r) z ↔ chain R x l y ∧ chain R y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change (R x a ∧ chain R a (l ++ y::r) z) ↔ (R x a ∧ chain R a l y) ∧ _
    rw [ih,and_assoc]

theorem flip_adj {a b : Spot} (h : adj a b) : adj b a := by unfold adj at *; omega

theorem chain_back {a b : Spot} {l : List Spot} (h : chain adj a l b) :
    chain adj b l.reverse a := by
  induction l generalizing a with
  | nil => exact flip_adj h
  | cons x l ih =>
    rw [List.reverse_cons,chain_split]
    exact ⟨ih h.2,flip_adj h.1⟩

structure Part where
  start : Spot
  mid : List Spot
  stop : Spot
  deriving Repr, DecidableEq

namespace Part
variable {a b : Part}
def cells (a : Part) := a.start :: (a.mid ++ [a.stop])
def valid (a : Part) := chain adj a.start a.mid a.stop

def append (a b : Part) : Part :=
  ⟨a.start,a.mid ++ a.stop :: b.start :: b.mid,b.stop⟩

theorem cells_append (a b : Part) : (a.append b).cells = a.cells ++ b.cells := by
  simp [append,cells,List.append_assoc]

theorem valid_append (h : a.valid) (k : b.valid) (m : adj a.stop b.start) :
    (a.append b).valid :=
  chain_split.mpr ⟨h,m,k⟩

def rev (a : Part) : Part := ⟨a.stop,a.mid.reverse,a.start⟩

theorem cells_rev (a : Part) : a.rev.cells = a.cells.reverse := by
  simp [cells,rev,List.reverse_append,List.append_assoc]

theorem valid_rev (h : a.valid) : a.rev.valid := chain_back h

theorem start_in (a : Part) : a.start ∈ a.cells := by simp [cells]
theorem stop_in (a : Part) : a.stop ∈ a.cells :=
  List.mem_cons_of_mem _ (mem_cat.mpr (.inr (by simp)))
end Part

inductive Rope (X : Type) where
  | done (a : Part)
  | more (a : Part) (z : X × Bool) (tail : Rope X)

namespace Rope
def start : Rope X → Spot
  | .done a | .more a _ _ => a.start
def stop : Rope X → Spot
  | .done a => a.stop
  | .more _ _ t => t.stop
def cells : Rope X → List Spot
  | .done a => a.cells
  | .more a _ t => a.cells ++ t.cells
def marks : Rope X → List (X × Bool)
  | .done _ => []
  | .more _ z t => z :: t.marks

def join : Rope X → Rope X → Rope X
  | .done a,.done b => .done (a.append b)
  | .done a,.more b z t => .more (a.append b) z t
  | .more a z u,b => .more a z (join u b)

@[simp] theorem join_start (a b : Rope X) : (a.join b).start = a.start := by
  cases a <;> cases b <;> rfl

@[simp] theorem join_stop (a b : Rope X) : (a.join b).stop = b.stop := by
  induction a with
  | done => cases b <;> rfl
  | more _ _ _ ih => exact ih

@[simp] theorem join_cells (a b : Rope X) : (a.join b).cells = a.cells ++ b.cells := by
  induction a with
  | done => cases b <;> simp [join,cells,Part.cells_append,List.append_assoc]
  | more _ _ _ ih => simp [join,cells,ih,List.append_assoc]

@[simp] theorem join_marks (a b : Rope X) : (a.join b).marks = a.marks ++ b.marks := by
  induction a with
  | done => cases b <;> rfl
  | more _ _ _ ih => simp [join,marks,ih]

def Linked (port : X × Bool → Bool → Spot) : Rope X → Prop
  | .done a => a.valid
  | .more a z t => a.valid ∧ a.stop=port z false ∧ t.start=port z true ∧ Linked port t

variable {port : X × Bool → Bool → Spot} {a b : Rope X}

theorem Linked.join (h : Linked port a) (k : Linked port b) (m : adj a.stop b.start) :
    Linked port (a.join b) := by
  induction a with
  | done x =>
    cases b with
    | done y => exact Part.valid_append h k m
    | more y z t => exact ⟨Part.valid_append h k.1 m,k.2⟩
  | more x z t ih =>
    exact ⟨h.1,h.2.1,(join_start _ _).trans h.2.2.1,ih h.2.2.2 m⟩

theorem first_mem (a : Rope X) : a.start ∈ a.cells := by
  cases a with
  | done a => exact a.start_in
  | more a _ _ => exact mem_cat.mpr (.inl a.start_in)

theorem Linked.occurs (h : Linked port a) {z} (m : z ∈ a.marks) :
    port z true ∈ a.cells := by
  induction a with
  | done => contradiction
  | more b q t ih =>
    apply mem_cat.mpr
    right
    rcases List.mem_cons.mp m with rfl|m
    · exact h.2.2.1 ▸ first_mem t
    exact ih h.2.2.2 m

end Rope
end MDGrid

