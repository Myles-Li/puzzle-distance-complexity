-- SPDX-License-Identifier: MIT
-- 八条相对坐标小路，17×17 方块。全部 local 断言由内核化简。
import MDAddress
namespace MDGrid.Patch
open MDScene
def vert : Part :=
  ⟨(0,-8),[(0,-7),(0,-6),(0,-5),(0,-4),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)],(0,8)⟩
def horiz : Part :=
  ⟨(-8,0),[(-7,0),(-6,0),(-5,0),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)],(8,0)⟩
def turnOut : Part :=
  ⟨(0,-8),[(0,-7),(0,-6),(0,-5),(0,-4),(0,-3),(0,-2),(0,-1),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)],(8,0)⟩
def turnIn : Part :=
  ⟨(-8,0),[(-7,0),(-6,0),(-5,0),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(0,-1),(0,-2),(0,-3),(0,-4),(0,-5),(0,-6),(0,-7)],(0,-8)⟩
def left : Part :=
  ⟨(-8,0),[(-7,0),(-6,0),(-5,0),(-4,0),(-3,0),(-3,1),(-2,1)],(-1,1)⟩
def right : Part :=
  ⟨(2,0),[(3,0),(4,0),(5,0),(6,0),(7,0)],(8,0)⟩
def above : Part :=
  ⟨(0,-8),[(0,-7),(0,-6),(0,-5),(0,-4),(0,-3),(0,-2),(-1,-2),(-1,-1)],(-1,0)⟩
def under : Part :=
  ⟨(2,1),[(2,2),(1,2),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)],(0,8)⟩

def box (p : Spot) := -8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8
def good (a : Part) := a.valid ∧ Fresh a.cells ∧ ∀ p ∈ a.cells, box p

def pre (b : Bool) := if b then above else left
def post (b : Bool) := if b then under else right
def flank (b : Bool) := (pre b).cells ++ (post b).cells

def simple (s : Bool) (bend : Bool) : Part :=
  if bend then (if s then turnOut else turnIn) else vert


private def goes (x y : Spot) : Bool :=
  decide ((x.1=y.1 ∧ (x.2+1=y.2 ∨ y.2+1=x.2)) ∨
    (x.2=y.2 ∧ (x.1+1=y.1 ∨ y.1+1=x.1)))

private def path (b : Spot) : Spot → List Spot → Bool
  | a,[] => goes a b
  | a,x::xs => goes a x && path b x xs

private def once : List Spot → Bool
  | [] => true
  | x::xs => decide (x ∉ xs) && once xs

private def fits (p : Spot) : Bool := decide (-8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8)

private def verify (a : Part) :=
  path a.stop a.start a.mid && once a.cells && a.cells.all fits

private theorem path_ok (b a : Spot) (l : List Spot) :
    path b a l = true ↔ chain adj a l b := by
  induction l generalizing a with
  | nil => simp [path,goes,chain,adj]
  | cons x l ih =>
    rw [path,chain,Bool.and_eq_true,ih]
    simp [goes,adj]

private theorem once_ok (l : List Spot) : once l=true ↔ Fresh l := by
  induction l with
  | nil => simp [once,Fresh]
  | cons x l ih => simp [once,Fresh,ih]

private theorem verified {a : Part} (h : verify a = true) : good a := by
  simp only [verify,Bool.and_eq_true,path_ok,once_ok,List.all_eq_true,fits,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem simple_good (s bend : Bool) : good (simple s bend) := by
  cases s <;> cases bend <;> apply verified <;> decide

theorem horizontal : good horiz := verified (by decide)

theorem pair_good (s : Bool) : good (pre s) ∧ good (post s) := by
  cases s <;> exact ⟨verified (by decide),verified (by decide)⟩

theorem clear : Fresh (flank false ++ flank true ++ MDVisit.cross.core) :=
  (once_ok _).mp (by decide)

theorem incoming_edge (b : Bool) : ∀ x ∈ (simple false b).cells, x.1 ≤ 0 := by
  have ok : (simple false b).cells.all (fun x => decide (x.1 ≤ 0)) = true := by
    cases b <;> decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using ok

theorem first (b : Bool) : (pre b).stop = crossPos b false := by cases b <;> rfl
theorem last (b : Bool) : (post b).start = crossPos b true := by cases b <;> rfl
theorem central : ∀ p ∈ MDVisit.cross.core, box p := by
  have ok : MDVisit.cross.core.all fits = true := by decide
  simpa only [List.all_eq_true,fits,decide_eq_true_eq,box] using ok

theorem flank_fresh (b : Bool) : Fresh (flank b) := by
  obtain ⟨f,g,_⟩ := fresh_cat.mp (fresh_cat.mp clear).1
  cases b
  · exact f
  exact g

theorem flank_unique {a b : Bool} {p : Spot} (m : p ∈ flank a) (n : p ∈ flank b) : a=b := by
  have d := (fresh_cat.mp (fresh_cat.mp clear).1).2.2
  cases a <;> cases b
  · rfl
  · exact False.elim (d p m n)
  · exact False.elim (d p n m)
  rfl

theorem flank_clear {a : Bool} {p : Spot} (m : p ∈ flank a) (n : p ∈ MDVisit.cross.core) :
    False := by
  apply (fresh_cat.mp clear).2.2 p _ n
  cases a
  · exact mem_cat.mpr (.inl m)
  exact mem_cat.mpr (.inr m)

theorem flank_box {a : Bool} {p : Spot} (m : p ∈ flank a) : box p :=
  (mem_cat.mp m).elim ((pair_good a).1.2.2 p) ((pair_good a).2.2.2 p)

end MDGrid.Patch
#print axioms MDGrid.Patch.clear

