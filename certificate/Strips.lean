-- SPDX-License-Identifier: MIT
-- 直线上的单格材料。端面二点属于管，开区间内部每格才另计一次。
import Activation

namespace Upper
open TileCharge Units

namespace Units

theorem closed_cons {s : Net} {u : Unit} {P : Cell → Prop} :
    Closed (u :: s) P ↔ (Open P u.gate → ∀ i, u.Has i → P i) ∧ Closed s P := by
  constructor
  · intro h
    exact ⟨h u (by simp),fun v hv => h v (List.mem_cons.mpr (.inr hv))⟩
  · intro h v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact h.2 v hv

theorem dot_open {s : Net} {P : Cell → Prop} (cl : Closed s P)
    {x : Cell} (h : Unit.dot x ∈ s) (entry : Open P x) : P x :=
  cl _ h entry _ (Unit.dot x).gate_in

def All (P : Cell → Prop) (s : Net) : Prop := ∀ i, Has s i → P i

theorem all_cat {P : Cell → Prop} {s t : Net} : All P (s ++ t) ↔ All P s ∧ All P t := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (has_cat.mpr (.inl hi)),fun i hi => h i (has_cat.mpr (.inr hi))⟩
  · intro h i hi
    exact (has_cat.mp hi).elim (h.1 i) (h.2 i)

theorem all_cons {P : Cell → Prop} {s : Net} {u : Unit} :
    All P (u :: s) ↔ (∀ i, u.Has i → P i) ∧ All P s := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (has_cons.mpr (.inl hi)),fun i hi => h i (has_cons.mpr (.inr hi))⟩
  · intro h i hi
    exact (has_cons.mp hi).elim (h.1 i) (h.2 i)

theorem all_nil (P : Cell → Prop) : All P [] := by simp [All,Has]

theorem all_dot {P : Cell → Prop} {x : Cell} (h : P x) : ∀ i, (Unit.dot x).Has i → P i := by
  intro i hi
  change i = x at hi
  rwa [hi]

theorem open_by {P : Cell → Prop} {x y : Cell} (p : P x) (e : Adj x y) : Open P y :=
  .inr ⟨x,p,e⟩

end Units

namespace Strip
def seq (f : Int → Cell) (a : Int) : Nat → Net
  | 0 => []
  | n+1 => Unit.dot (f (a+1)) :: seq f (a+1) n

def line (f : Int → Cell) (a b : Int) := seq f a (b-a-1).toNat

def Straight (f : Int → Cell) : Prop :=
  (∀ i j, f i = f j → i = j) ∧ ∀ i, Adj (f i) (f (i+1))

variable {a b : Int} {f : Int → Cell} {P : Cell → Prop}

theorem seq_count (f : Int → Cell) (a : Int) (k : Nat) :
    total Unit.boxes (seq f a k) = 0 ∧ total Unit.dots (seq f a k) = k := by
  induction k generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp [seq,total,Unit.boxes,Unit.dots,(ih (a+1)).1,(ih (a+1)).2,Nat.add_comm]

theorem count (f : Int → Cell) (ab : a < b) :
    total Unit.boxes (line f a b) = 0 ∧ (total Unit.dots (line f a b) : Int) = b-a-1 := by
  obtain ⟨h,g⟩ := seq_count f a (b-a-1).toNat
  exact ⟨h,by rw [line,g,Int.toNat_of_nonneg (by omega : 0 ≤ b-a-1)]⟩

theorem seq_has (f : Int → Cell) (a : Int) (k : Nat) (x : Cell) :
    Has (seq f a k) x ↔ ∃ i, a < i ∧ i ≤ a+k ∧ x = f i := by
  induction k generalizing a with
  | zero =>
    constructor
    · simp [seq,Has]
    · rintro ⟨i,h,j,_⟩
      omega
  | succ k ih =>
    rw [seq,has_cons,ih]
    constructor
    · rintro (eq | ⟨i,h,j,eq⟩)
      · exact ⟨a+1,by omega,by omega,eq⟩
      · exact ⟨i,by omega,by omega,eq⟩
    · rintro ⟨i,h,j,eq⟩
      by_cases le : i = a+1
      · subst i
        exact .inl eq
      · exact .inr ⟨i,by omega,by omega,eq⟩

theorem has (f : Int → Cell) (ab : a < b) (x : Cell) :
    Has (line f a b) x ↔ ∃ i, a < i ∧ i < b ∧ x = f i := by
  rw [line,seq_has,Int.toNat_of_nonneg (by omega : 0 ≤ b-a-1)]
  constructor <;> rintro ⟨i,h,j,eq⟩ <;> exact ⟨i,h,by omega,eq⟩

theorem seq_packed (sf : Straight f) (a : Int) (k : Nat) : Packed (seq f a k) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih _⟩
    intro x hx h
    change x = f (a+1) at hx
    obtain ⟨i,lt,_,eq⟩ := (seq_has _ _ _ _).mp h
    have same := sf.1 _ _ (hx.symm.trans eq)
    omega

theorem packed (sf : Straight f) (a b : Int) : Packed (line f a b) :=
  seq_packed sf a _

theorem seq_go (sf : Straight f) (k : Nat) (cl : Closed (seq f a k) P)
    (p : P (f a)) : All P (seq f a k) ∧ P (f (a+k)) := by
  induction k generalizing a with
  | zero => exact ⟨all_nil P,by simpa using p⟩
  | succ k ih =>
    rw [seq] at cl ⊢
    have h := dot_open cl (x := f (a+1)) (by simp) (open_by p (sf.2 a))
    obtain ⟨t,tail⟩ := ih (closed_cons.mp cl).2 h
    exact ⟨all_cons.mpr ⟨all_dot h,t⟩,by rw [show a + ((k+1:Nat):Int) = a+1+k by omega]; exact tail⟩

theorem seq_back (sf : Straight f) (k : Nat) (cl : Closed (seq f a k) P)
    (p : P (f (a+k+1))) : All P (seq f a k) ∧ P (f (a+1)) := by
  induction k generalizing a with
  | zero => exact ⟨all_nil P,by simpa using p⟩
  | succ k ih =>
    rw [seq] at cl ⊢
    obtain ⟨t,first⟩ := ih (closed_cons.mp cl).2 (by
      rw [show a+1+k+1 = a + ((k+1 : Nat) : Int)+1 by omega]
      exact p)
    have h := dot_open cl (x := f (a+1)) (by simp) (open_by first (symm (sf.2 (a+1))))
    exact ⟨all_cons.mpr ⟨all_dot h,t⟩,h⟩

theorem go (sf : Straight f) (ab : a < b) (cl : Closed (line f a b) P)
    (p : P (f a)) : All P (line f a b) ∧ Open P (f b) := by
  obtain ⟨all,e⟩ := seq_go sf _ cl p
  have eq : a + ((b-a-1).toNat:Int) + 1 = b := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b-a-1)]
    omega
  have edge := sf.2 (a + ((b-a-1).toNat:Int))
  rw [eq] at edge
  exact ⟨all,open_by e edge⟩

theorem back (sf : Straight f) (ab : a < b) (cl : Closed (line f a b) P)
    (p : P (f b)) : All P (line f a b) ∧ Open P (f a) := by
  have eq : a + ((b-a-1).toNat:Int) + 1 = b := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b-a-1)]
    omega
  obtain ⟨all,e⟩ := seq_back sf _ cl (by rwa [eq])
  exact ⟨all,open_by e (symm (sf.2 _))⟩

end Strip

-- 平移与转置够用。四臂可以从任一方向进入。
structure Frame where
  origin : Cell
  swap : Bool

namespace Frame
def pt (f : Frame) (x y : Int) : Cell :=
  if f.swap then (f.origin.1 + y, f.origin.2 + x) else (f.origin.1 + x, f.origin.2 + y)

theorem inj (f : Frame) {x y z w : Int} (e : f.pt x y = f.pt z w) :
    x = z ∧ y = w := by
  rcases f with ⟨o,b⟩
  cases b <;> simp [pt] at e <;> omega

def row (f : Frame) (y : Int) := fun x => f.pt x y
def col (f : Frame) (x : Int) := fun y => f.pt x y

theorem row_ok (f : Frame) (y : Int) : Strip.Straight (f.row y) := by
  refine ⟨fun _ _ h => (f.inj h).1,?_⟩
  rcases f with ⟨o,b⟩
  cases b <;> intro i <;> simp [row,pt,Adj] <;> omega

theorem col_ok (f : Frame) (x : Int) : Strip.Straight (f.col x) := by
  refine ⟨fun _ _ h => (f.inj h).2,?_⟩
  rcases f with ⟨o,b⟩
  cases b <;> intro i <;> simp [col,pt,Adj] <;> omega

end Frame
#print axioms Strip.go
#print axioms Strip.back
end Upper
