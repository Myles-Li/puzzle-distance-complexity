-- SPDX-License-Identifier: MIT
import GridEmit

/-!
完全展开的双端棋盘表。每条记录保留坐标及该坐标允许的两个标签，
按行列全表排序。除边长、目标空格和阈值外，没有输入函数或存在证书。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost
variable {m n r : Nat}

structure Offer where
  n : Nat
  blank : Pos n
  K : Nat
  rows : List (Pos n × Pos n × Pos n)

namespace Offer

def read (x : Pos n) : List (Pos n × Pos n × Pos n) → Pos n × Pos n
  | [] => (x,x)
  | (i,l,r)::t => if x=i then (l,r) else read x t

def left (a : Offer) : Board a.n := fun x => (read x a.rows).1
def right (a : Offer) : Board a.n := fun x => (read x a.rows).2
def fill (a : Offer) := Filled a.left a.right
def rule (a : Offer) := ordinary a.blank

def Legal (a : Offer) (m : Nat) : Prop :=
  Corner a.blank ∧ a.K + 2*m ≤ 2*(a.n*a.n) ∧
  a.rows.map Prod.fst = locations a.n ∧ a.rows.length = a.n*a.n ∧
  Number a.fill (2^m) ∧ Number (fun x => a.left x ≠ a.right x) (3*m) ∧
  (∀ A, a.fill A → A a.blank = a.blank ∧ Within a.rule A (rescue a.n) ∧
    ∀ x, MD (emb (A x)) (emb x) ≤ 2)

def format (l r : Board n) (ps : List (Pos n)) := ps.map (fun x => (x,l x,r x))

theorem position (l r : Board n) (ps : List (Pos n)) :
    (format l r ps).map Prod.fst = ps := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem lookup (l r : Board n) (ps : List (Pos n)) (x : Pos n) (h : x ∈ ps) :
    read x (format l r ps) = (l x,r x) := by
  induction ps with
  | nil => contradiction
  | cons i ps ih =>
    simp only [format,List.map_cons,read]
    by_cases e : x=i
    · rw [e,if_pos rfl]
    rw [if_neg e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

end Offer

def save (p : Panel m) : Offer :=
  ⟨p.side,p.blank,p.base,Offer.format (p.board (zeros m)) (p.board (ones m)) (locations p.side)⟩

theorem left_eq (p : Panel m) : (save p).left = p.board (zeros m) := by
  funext x
  exact congrArg Prod.fst (Offer.lookup _ (p.board (ones m)) _ x (in_locations x))

theorem right_eq (p : Panel m) : (save p).right = p.board (ones m) := by
  funext x
  exact congrArg Prod.snd (Offer.lookup (p.board (zeros m)) _ _ x (in_locations x))

theorem fill_eq (p : Panel m) : (save p).fill = boards p := by
  unfold Offer.fill
  rw [left_eq,right_eq]
  rfl

theorem Complete.saved {p : Panel m} (h : Complete p) : (save p).Legal m := by
  refine ⟨p.corner,h.small.1,Offer.position _ _ _,?_,?_,?_,?_⟩
  · simp [save,Offer.format]
  · rw [fill_eq]
    exact h.cube.countAll
  · rw [left_eq,right_eq]
    exact h.endpoints.1
  rw [fill_eq]
  exact h.endpoints.2

def issue (f : Statement m (Fin r)) := save (compile f)

theorem issued (f : Statement m (Fin r)) :
    let a := issue f
    a.n ≤ degreeFive m r f.size ∧ a.Legal m ∧
      (WorstLE a.rule a.fill a.K ↔ ∀ z, ∃ y, Holds f z y) ∧
      (∀ t, Number (fun A => a.fill A ∧ Within a.rule A a.K) t ↔
        Number (fun z => ∃ y, Holds f z y) t) := by
  obtain ⟨bound,h,v⟩ := compile_ok f
  refine ⟨bound,h.saved,?_⟩
  dsimp only [issue]
  rw [fill_eq]
  exact ⟨h.worst v,h.count v⟩

#print axioms Offer.lookup
#print axioms fill_eq
#print axioms Complete.saved
#print axioms issue
#print axioms issued

def advice (f : Statement m (Fin r)) := save (direct (commonForm f))

theorem advised (f : Statement m (Fin r)) :
    let a := advice f
    a.n ≤ extent (m+1) r (f.size+12) ∧ a.Legal (m+1) ∧
    (∀ A, a.fill A → Exact a.rule A a.K) ∧
    (∀ i, Common a.blank a.fill i ↔ i = true ∧ ∀ x, ∃ y, Holds f x y) ∧
    ((∃ i, Common a.blank a.fill i) ↔ ∀ x, ∃ y, Holds f x y) := by
  obtain ⟨bound,h⟩ := direct_ok (commonForm f)
  rw [common_size] at bound
  have total : ∀ z, ∃ y, Directed (commonForm f) z y := fun z => ⟨_,common_default f z⟩
  have eq (i : Bool) := (h.common total i).trans (common_assignment f i)
  refine ⟨bound,h.complete.saved,?_⟩
  dsimp only [advice]
  rw [fill_eq]
  exact ⟨fun _ => h.equal_length total,eq,fun ⟨i,c⟩ => ((eq i).mp c).2,
    fun all => ⟨true,(eq _).mpr ⟨rfl,all⟩⟩⟩

#print axioms advice
#print axioms advised

end Grid
