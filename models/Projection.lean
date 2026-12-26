/-
 SPDX-License-Identifier: MIT
 投影盘和逐步交换。坐标从 1 开始，true 为纵向，false 为横向。
-/
import ClearRows
import Budget

open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1500000
abbrev Pos := Int × Int
abbrev Box (T : Type) := Board T × Pos
abbrev Sub {T : Type} (labels : List T) := {i : T // i ∈ labels}

def project {T : Type} (labels : List T) (x : Box T) : Box (Sub labels) :=
  (fun i => x.1 i.val, x.2)
def vertical (u v : Pos) : Bool := decide (u.1 ≠ v.1)

variable {T : Type}
def RealEdge (n : Nat) (x y : Box T) : Prop :=
  Proper n x.1 x.2 ∧ InBoard n y.2 ∧ Adj x.2 y.2 ∧
  y.1=scatter x.1 x.2 y.2 ∧ ∃ i, x.1 i = y.2

def rule (n : Nat) (labels : List T) (x : Box (Sub labels))
    (a : Tag T) (y : Box (Sub labels)) : Prop :=
  Proper n x.1 x.2 ∧ InBoard n y.2 ∧ Adj x.2 y.2 ∧
  y.1=scatter x.1 x.2 y.2 ∧ a.2=vertical x.2 y.2 ∧
  (a.1=none ∨ ∃ i : Sub labels, a.1=some i.val) ∧
  ∀ i : Sub labels, x.1 i = y.2 ↔ a.1=some i.val

theorem restrict {n : Int} {x : Box T} (ok : Proper n x.1 x.2) (labels : List T) :
    Proper n (project labels x).1 (project labels x).2 :=
  ⟨ok.blank,fun i => ok.labeled i.val,fun i => ok.apart i.val,
   fun _ _ e => Subtype.eq (ok.unique _ _ e)⟩

theorem simulate [DecidableEq T] (n : Nat) (x y : Box T) (e : RealEdge n x y) :
    ∃ a : Full T, ∀ labels, rule n labels (project labels x)
      (forget labels a) (project labels y) := by
  obtain ⟨ok,good,adj,sw,i,hit⟩ := e
  refine ⟨(i,vertical x.2 y.2),?_⟩
  intro labels
  refine ⟨restrict ok _,good,adj,?_,rfl,?_,?_⟩
  · funext j
    exact congrFun sw j.val
  · by_cases inside : i∈labels
    · exact Or.inr ⟨⟨i,inside⟩,by simp [forget,inside]⟩
    · exact Or.inl (by simp [forget,inside])
  · intro j
    change x.1 j.val=y.2 ↔ (if i∈labels then some i else none) = some j.val
    constructor
    · intro he
      have eq := ok.unique i j.val (hit.trans he.symm)
      rw [eq]
      simp [j.property]
    · intro he
      split at he
      · rw [←Option.some.inj he]; exact hit
      · contradiction

def price (v : Bool) (s : Board T) (z w : Pos) : Cost T :=
  if vertical z w=v then toll s w else zero

inductive Path (n : Int) :
    Board T → Pos → Board T → Pos → Cost T → Cost T → Nat → Prop
  | stay (s : Board T) (z : Pos) : Path n s z s z zero zero 0
  | step {s : Board T} {z w : Pos} (valid : InBoard n w) (adj : Adj z w) :
      Path n s z (scatter s z w) w (price true s z w) (price false s z w) 1
  | join {s t u : Board T} {z x y : Pos} {v h v' h' : Cost T} {a b : Nat}
      (first : Path n s z t x v h a) (second : Path n t x u y v' h' b) :
      Path n s z u y (plus v v') (plus h h') (a+b)

variable {n : Int} {s t u : Board T} {z w y : Pos} {v v' h h' : Cost T} {a b : Nat}

theorem preserve (run : Path n s z t w v h a) (ok : Proper n s z) : Proper n t w := by
  induction run with
  | stay => exact ok
  | join _ _ ih jh => exact jh (ih ok)
  | @step s z w valid adj =>
    have ne : z≠w := by intro eq; subst w; unfold Adj at adj; omega
    refine ⟨valid,?_,?_,?_⟩
    · intro i
      unfold scatter; split
      · exact ok.blank
      · exact ok.labeled i
    · intro i
      unfold scatter; split <;> assumption
    · intro i j e
      apply ok.unique
      unfold scatter at e
      split at e <;> split at e
      · rename_i f g; exact f.trans g.symm
      · exact (ok.apart j e.symm).elim
      · exact (ok.apart i e).elim
      · exact e

theorem liftClear (run : Trace n s z t w v a) : Path n s z t w v zero a := by
  induction run with
  | stay => exact .stay _ _
  | @move s z w valid adj paid =>
    have fe := Path.step (s:=s) valid adj
    by_cases hor : z.1=w.1
    · have ht : toll s w=zero := by funext i; simp [zero,toll,paid hor i]
      simpa [price,vertical,hor,ht] using fe
    · simpa [price,vertical,hor] using fe
  | join _ _ ih jh =>
    have all := ih.join jh
    rw [show plus (zero : Cost T) zero = zero by funext i; rfl] at all
    exact all

theorem before (l : Path n s z s w zero zero a) (r : Path n s w t y v h b) :
    Path n s z t y v h (a+b) := by
  have all := l.join r
  have he (g : Cost T) : plus zero g = g := by funext i; simp [plus,zero]
  rwa [he,he] at all

theorem after (l : Path n s z t w v h a) (r : Path n t w t y zero zero b) :
    Path n s z t y v h (a+b) := by
  have all := l.join r
  have he (g : Cost T) : plus g zero = g := by funext i; simp [plus,zero]
  rwa [he,he] at all

#print axioms simulate
#print axioms liftClear
end Parking
