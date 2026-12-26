-- SPDX-License-Identifier: MIT
-- 一个旧方盘的数字编号及其在大盘里的平移。o 表示旧盘的右下角。
import MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDStair
set_option maxHeartbeats 900000
variable {n N k r : Nat} {o p q : Pos}

theorem cancel (n : Nat) (o p : Pos) : undo n o (place n o p)=p := by
  apply Prod.ext <;> simp only [undo,place] <;> omega

theorem cancel_back (n : Nat) (o p : Pos) : place n o (undo n o p)=p := by
  apply Prod.ext <;> simp only [undo,place] <;> omega

theorem put_corner (n : Nat) (o : Pos) : place n o (corner n)=o := by
  apply Prod.ext <;> simp only [place,corner] <;> omega

theorem undo_corner (n : Nat) (o : Pos) : undo n o o=corner n := by simp [undo,corner]; omega

theorem put_inj (n : Nat) (o : Pos) (h : place n o p=place n o q) : p=q := by
  have e := congrArg (undo n o) h
  simpa only [cancel] using e

theorem undo_inj (n : Nat) (o : Pos) (h : undo n o p=undo n o q) : p=q := by
  have e := congrArg (place n o) h
  simpa only [cancel_back] using e

theorem dist (n : Nat) (o p q : Pos) :
    Geo.md (place n o p) (place n o q)=Geo.md p q := by
  simp only [Geo.md,place]; omega

theorem dist_undo (n : Nat) (o p q : Pos) :
    Geo.md (undo n o p) (undo n o q)=Geo.md p q := by
  simp only [Geo.md,undo]; omega

theorem put_adj (n : Nat) (o : Pos) (d : Adj p q) :
    Adj (place n o p) (place n o q) := by
  simp only [Adj,place] at *; omega

theorem undo_adj (n : Nat) (o : Pos) (d : Adj p q) :
    Adj (undo n o p) (undo n o q) := by
  simp only [Adj,undo] at *; omega

theorem gate (a : 0<n) (o : Pos) : Old n o o := by
  rw [Old,undo_corner]
  simp only [corner,InBoard]; omega

theorem put_old (o : Pos) (x : InBoard n p) : Old n o (place n o p) := by
  rw [Old,cancel]; exact x

theorem put_core (o : Pos) (x : Slot n p) : Core n o (place n o p) :=
  ⟨put_old o x.1,fun h => x.2 (put_inj n o (h.trans (put_corner n o).symm))⟩

theorem undo_slot (x : Core n o p) : Slot n (undo n o p) :=
  ⟨x.1,fun h => x.2 (undo_inj n o (h.trans (undo_corner n o).symm))⟩

theorem to_near (k : Nat) (h : Old n o p) : Near k n o p :=
  ⟨p,h,by simp [Geo.md]⟩

theorem Ring.extent {s : Fin k → Nat} (R : Ring s N r) {i j : Fin k}
    (a : Old (s i) (R.o i) p) (b : Old (s j) (R.o j) p) : i=j :=
  R.sep i j p (to_near r a) (to_near r b)

structure Window (n N : Nat) where
  o : Pos
  pos : 0<n
  fit : ∀ p, Old n o p → InBoard N p ∧ p≠corner N

def Ring.win {s : Fin k → Nat} (R : Ring s N r) (i : Fin k) : Window (s i) N :=
  ⟨R.o i,R.sides i,R.fits i⟩

namespace Window
variable (W : Window n N) {X : Normal n} {A : Normal N}

def label (i : Number n) : Number N :=
  index (show Slot N (place n W.o (cell n i)) from W.fit _ (put_old _ (cell_inside _ i).1))

theorem dest (i : Number n) : cell N (W.label i)=place n W.o (cell n i) :=
  index_ok _

theorem unique (i j : Number n) (e : W.label i=W.label j) : i=j := by
  have d := congrArg (cell N) e
  rw [dest,dest] at d
  exact cell_inj n _ _ (put_inj _ _ d)

theorem core (i : Number n) : Core n W.o (cell N (W.label i)) := by
  rw [dest]
  exact put_core _ (cell_inside _ _)

theorem tag {j : Number N} (h : Core n W.o (cell N j)) : W.label (index (undo_slot h))=j := by
  apply cell_inj N
  rw [dest,index_ok,cancel_back]

def Copy (X : Normal n) (A : Normal N) :=
  ∀ i, A.1 (W.label i)=place n W.o (X.1 i)

def Fresh (A : Normal N) :=
  ∀ i, A.1 (W.label i)=cell N (W.label i)

theorem origin : W.Fresh (rowGoal N) := fun _ => rfl

def shrink (A : Normal N) : Normal n :=
  (fun i => undo n W.o (A.1 (W.label i)),
    if Old n W.o A.2 then undo n W.o A.2 else corner n)

theorem away (p : Pos) (h : ¬Core n W.o p) :
    (if Old n W.o p then undo n W.o p else corner n)=corner n := by
  split
  · rename_i hp
    have eq : p=W.o := by
      by_cases e : p=W.o
      · exact e
      exact (h ⟨hp,e⟩).elim
    rw [eq,undo_corner]
  rfl

theorem reduced (h : W.Copy X A) (x : X.2=corner n) (a : ¬Core n W.o A.2) :
    W.shrink A=X := by
  refine Prod.ext ?_ ((W.away _ a).trans x.symm)
  funext i
  exact (congrArg (undo n W.o) (h i)).trans (cancel _ _ _)

theorem final : W.shrink (rowGoal N)=rowGoal n := by
  refine W.reduced (fun i => W.dest i) rfl ?_
  intro h
  exact (W.fit _ h.1).2 rfl

-- 从任一外部牌的初终点矩形中，删去旧角后不应留下任何旧格。
def Guard (A : Normal N) := ∀ j, ¬Core n W.o (cell N j) →
  ∀ p, Geo.md (A.1 j) p+Geo.md p (cell N j)=Geo.md (A.1 j) (cell N j) →
    ¬Core n W.o p

structure Set (X : Normal n) (A : Normal N) : Prop where
  marks : W.Copy X A
  guard : W.Guard A
  blank : ¬Core n W.o A.2
end Window

#print axioms Window.final
#print axioms Window.tag
end MDStair
