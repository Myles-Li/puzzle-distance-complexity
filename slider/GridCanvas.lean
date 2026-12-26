-- SPDX-License-Identifier: MIT
import GridBilling

/-!
随机存取版本的逐格交付。每个坐标有独立数组槽，初始全为空，
后写的微块覆盖先写者。此处证明覆盖顺序与原本从前向后查表完全一致，
不需要输入微块不交、合法或在盘内的额外假设。
-/
namespace Grid.StaticPrint
open TileCharge Physical PuzzleLogic Upper.Effort
variable {n : Nat}

def address (p : Pos n) := p.1.val*n + p.2.val

theorem address_bound (p : Pos n) : address p < n*n := by
  have h := Nat.mul_le_mul_right n p.1.isLt
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) h

theorem address_eq (p q : Pos n) : address p = address q ↔ p=q := by
  constructor
  · intro e
    have c := congrArg (fun v => v % n) e
    simp only [address,Nat.add_comm (_*n),Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt p.2.isLt,Nat.mod_eq_of_lt q.2.isLt] at c
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    unfold address at e
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right pos (by omega))) (Fin.ext c)
  rintro rfl
  rfl

structure Canvas (n : Nat) where
  cells : Array (Option Cell)
  size : cells.size = n*n

namespace Canvas

def blank (n : Nat) : Canvas n := ⟨Array.mkArray (n*n) none,Array.size_mkArray _ _⟩

theorem fits (a : Canvas n) (p : Pos n) : address p < a.cells.size := by
  rw [a.size]; exact address_bound p

def get (a : Canvas n) (p : Pos n) := a.cells[address p]'(a.fits p)

def put (a : Canvas n) (p : Pos n) (v : Cell) : Canvas n :=
  ⟨a.cells.set ⟨address p,a.fits p⟩ (some v), (Array.size_set _ _ _).trans a.size⟩

theorem put_eq (a : Canvas n) (p q : Pos n) (v : Cell) :
    (a.put q v).get p = if q=p then some v else a.get p := by
  unfold get put
  rw [Array.getElem_set]
  simp only [address_eq]

theorem constant {u : Option Cell} (k : Nat) (mem : u ∈ List.replicate k none) :
    u = none := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [List.replicate] at mem
    exact (List.mem_cons.mp mem).elim id ih

theorem blank_eq (p : Pos n) : (blank n).get p = none :=
  constant (n*n) (List.get_mem (blank n).cells.data (address p) ((blank n).fits p))

def write (a : Canvas n) (β : Pos n) (x y : Cell) : Canvas n :=
  let q := Upper.index β x
  if emb q=x then a.put q y else a

theorem write_eq (a : Canvas n) (β p : Pos n) (x y : Cell) :
    (a.write β x y).get p = if emb p=x then some y else a.get p := by
  by_cases hit : emb p=x
  · subst x
    simp [write,put_eq]
  simp only [write,if_neg hit]
  split
  · next h =>
    have ne : Upper.index β x ≠ p := by
      intro eq
      exact hit ((congrArg emb eq.symm).trans h)
    rw [put_eq,if_neg ne]
  rfl

#print axioms address_eq
#print axioms put_eq
#print axioms blank_eq
#print axioms write_eq
end Canvas

namespace Canvas

def stroke (β : Pos n) (m : Mark) : List Cell → Canvas n → Meter (Canvas n)
  | [],a => ⟨a,1⟩
  | x::xs,a =>
    let ⟨t,c⟩ := stroke β m xs (a.write β x (letter m x))
    ⟨t,c+22⟩

theorem stroke_eq (β p : Pos n) (m : Mark) (xs : List Cell) (a : Canvas n) :
    (stroke β m xs a).out.get p =
      (if emb p ∈ xs then some (letter m (emb p)) else a.get p) ∧
    (stroke β m xs a).cost = 22*xs.length+1 := by
  induction xs generalizing a with
  | nil => simp [stroke]
  | cons x xs ih =>
    have h := ih (a.write β x (letter m x))
    rw [stroke]
    generalize stroke β m xs (a.write β x (letter m x)) = t at h ⊢
    cases t with
    | mk t c =>
      simp only [List.mem_cons,List.length_cons] at *
      refine ⟨?_,by have := h.2; omega⟩
      simp only [h.1,write_eq]
      by_cases eq : emb p=x
      · subst x; simp
      simp [eq]

def sketch (β : Pos n) : List Mark → Meter (Canvas n)
  | [] => ⟨blank n,n*n+1⟩
  | m::ms =>
    let ⟨s,c⟩ := sketch β ms
    let ⟨t,d⟩ := stroke β m m.labels s
    ⟨t,c+d+3⟩

theorem sketch_step (β : Pos n) (m : Mark) (ms : List Mark) :
    let t := sketch β ms
    let u := stroke β m m.labels t.out
    sketch β (m::ms) = ⟨u.out,t.cost+u.cost+3⟩ := by
  rw [sketch]

theorem sketch_eq (β p : Pos n) (ms : List Mark) :
    ((sketch β ms).out.get p).getD (emb p) = readCell ms (emb p) ∧
    (sketch β ms).cost = n*n + 92*ms.length + 1 := by
  induction ms with
  | nil =>
    simp [sketch,blank_eq,readCell,lookup]
  | cons m ms ih =>
    have h := stroke_eq β p m m.labels (sketch β ms).out
    rw [sketch_step]
    simp only [h.1,h.2,List.length_cons,ih.2]
    constructor
    · by_cases hit : emb p ∈ m.labels
      · simp [readCell,lookup,hit]
      simp only [if_neg hit,readCell,lookup]
      exact ih.1
    rw [show m.labels.length = 4 from rfl]
    omega

#print axioms stroke_eq
#print axioms sketch_eq
end Canvas

end Grid.StaticPrint
