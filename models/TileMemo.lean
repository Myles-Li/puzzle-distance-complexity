-- SPDX-License-Identifier: MIT
-- 分层求值时缓存本层各门输出，避免把扇出电路展开成指数大的求值树。
-- 以下单位记录查表和门数。每个表项测试一次，直接输入或空表记一次，每个门再记一次。
import RibbonRoot
namespace TileNet.Memo
open AIG DirectedTRVB
variable {I G : Type} [DecidableEq G]
abbrev Row (G : Type) := List (G × Bool)
abbrev Value := Bool × Nat

def seek (g : G) : Row G → Value
  | [] => (false,1)
  | (i,b)::s => if g=i then (b,1) else
    let r := seek g s
    (r.1,r.2+1)

def getVal (x : I → Bool) (s : Row G) : Wire I G → Value
  | .inl i => (x i,1)
  | .inr g => seek g s

def read (x : I → Bool) (s : Row G) (t : Bit I G) : Value :=
  let z := getVal x s t.1
  (if t.2 then !z.1 else z.1,z.2)

variable (d : Circuit I G) (x : I → Bool)

def gate (s : Row G) (g : G) : Value :=
  let r := read x s (d.left g)
  let t := read x s (d.right g)
  (r.1 && t.1,r.2+t.2+1)

def layer (s : Row G) : List G → Row G × Nat
  | [] => ([],0)
  | g::gs =>
    let u := gate d x s g
    let r := layer s gs
    ((g,u.1)::r.1,u.2+r.2)

def run (gs : Enum G) : Nat → Row G × Nat
  | 0 => ([],0)
  | k+1 =>
    let old := run gs k
    let next := layer d x old.1 gs.seq
    (next.1,old.2+next.2)

def evaluate (gs : Enum G) (k : Nat) :=
  let t := (run d x gs k).1
  fun w => (getVal x t w).1

theorem hits (s : Row G) (xs : List G) (g : G) (h : g∈xs) :
    (seek g (layer d x s xs).1).1=(gate d x s g).1 := by
  induction xs with
  | nil => contradiction
  | cons i is ih =>
    by_cases eq : g=i
    · subst g
      simp [layer,seek]
    simp only [layer,seek,if_neg eq]
    exact ih ((List.mem_cons.mp h).resolve_left eq)

theorem same (gs : Enum G) (k : Nat) : evaluate d x gs k = valueAt d x k := by
  induction k with
  | zero => funext z; cases z <;> rfl
  | succ k ih =>
    funext z
    cases z with
    | inl => rfl
    | inr g =>
      change (seek g (layer d x (run d x gs k).1 gs.seq).1).1=_
      rw [hits d x _ _ _ (gs.every _),valueAt,← ih]
      rfl

theorem seek_cost (g : G) (s : Row G) : (seek g s).2≤s.length+1 := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    cases i with
    | mk h b =>
      simp only [seek,List.length_cons]
      split <;> simp only <;> omega

theorem wire_cost (s : Row G) (v : Wire I G) : (getVal x s v).2≤s.length+1 := by
  cases v with
  | inl => exact Nat.le_add_left _ _
  | inr i => exact seek_cost i s

theorem gate_cost (s : Row G) (i : G) : (gate d x s i).2≤2*s.length+3 := by
  have a := wire_cost x s (d.left i).1
  have b := wire_cost x s (d.right i).1
  simp only [gate,read]
  omega

theorem layer_cost (s : Row G) (xs : List G) :
    (layer d x s xs).1.length=xs.length ∧
    (layer d x s xs).2≤xs.length*(2*s.length+3) := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i xs ih =>
    simp only [layer,List.length_cons,ih.1,Nat.succ_mul xs.length,true_and]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih.2 (gate_cost d x s i)

theorem run_cost (gs : Enum G) (k : Nat) :
    let n := gs.seq.length
    (run d x gs k).1.length≤n ∧ (run d x gs k).2≤k*(n*(2*n+3)) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨len,bound⟩ := layer_cost d x (run d x gs k).1 gs.seq
    simp only [run,Nat.succ_mul k]
    exact ⟨Nat.le_of_eq len,Nat.add_le_add ih.2
      (Nat.le_trans bound (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih.1) 3)))⟩

variable {d} {B : Type} [DecidableEq I] [DecidableEq B] {is : Enum I} {gs : Enum G}
    {f : ArcNet.Network B} {φ : Vertex I G → B} {z : I}

def tree (l : Layers d) (p : Frame.Program d is gs z f φ) (x : I → Bool) :=
  let cached := evaluate d x gs l.depth
  let assignment := FormulaCompile.lift (cnf d) cached
  DirectedTRVB.build (Frame.data p) (Bosboom.collapsed f φ (Frame.anchor z)) true (x z)
    (fun _ => 0) (Cubic.insert (Bosboom.realizedK p (Frame.anchor z) assignment))

theorem tree_eq (l : Layers d) (p : Frame.Program d is gs z f φ) (x : I → Bool) :
    tree l p x=Frame.build l p x := by
  simp only [tree,same]
  rfl

#print axioms same
#print axioms run_cost
#print axioms tree_eq
end TileNet.Memo
