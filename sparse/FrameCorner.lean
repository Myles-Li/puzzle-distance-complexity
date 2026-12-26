-- 取 kb<n，右下角不在铺线方阵，保留一个边格即可容纳真实的目标空格。
import sparse.FrameArray
namespace Rated
open SlideCore SharedGrid Address Freight
variable {n N k b i j t l r c w x D h v : Nat} {safe : Cell → Prop}

noncomputable def SlotPlan.draw (z : SlotPlan k b N) (p : Plane k b) (n i : Nat) : Cell :=
  if i=0 then corner n else z.schema.embed p i

theorem SlotPlan.corner (z : SlotPlan k b N) (p : Plane k b) (n : Nat) :
    z.draw p n 0=SlideCore.corner n := if_pos rfl

theorem SlotPlan.ordinary (z : SlotPlan k b N) (p : Plane k b) (lo : 0<i) (hi : i≤N) :
    z.draw p n i=(place p.h (z.cell i).1,place p.v (z.cell i).2) := by
  rw [draw,if_neg (by omega : i≠0),Schema.embed]
  simp only [schema,list,if_pos hi,Plane.atCell]

theorem SlotPlan.row (z : SlotPlan k b N) (p : Plane k b) (lo : 0<i) (hi : i≤full k b) :
    z.draw p n (N+i)=p.atCell (horAddr k b i) := by
  simp only [draw,if_neg (by omega : N+i≠0),Schema.embed,schema,list,
    if_neg (by omega : ¬N+i≤N),if_pos (by omega : N+i≤N+full k b),Nat.add_sub_cancel_left]

theorem SlotPlan.col (z : SlotPlan k b N) (p : Plane k b) (lo : 0<i) :
    z.draw p n (N+full k b+i)=p.atCell (verAddr k b i) := by
  simp only [draw,if_neg (by omega : N+full k b+i≠0),Schema.embed,schema,list,
    if_neg (by omega : ¬N+full k b+i≤N),if_neg (by omega : ¬N+full k b+i≤N+full k b),
    Nat.add_sub_cancel_left]

theorem SlotPlan.stable (z : SlotPlan k b N) (p q : Plane k b) (hi : i≤N) :
    dist (z.draw p n i) (z.draw q n i)≤8 := by
  by_cases e : i=0
  · simp [e,SlotPlan.corner,dist]
  rw [z.ordinary p (by omega) hi,z.ordinary q (by omega) hi]
  exact p.short q _ _

theorem SlotPlan.cost (z : SlotPlan k b N) (p q : Plane k b) (n : Nat) :
    ExactShift.cost (supportSize N (full k b) (thinSize k b)) (z.draw p n) (z.draw q n) ≤
      (N+1)*8+(full k b+thinSize k b)*(b+4) := by
  apply frame_cost (fun _ h => z.stable p q h)
  intro j lo hi
  rw [draw,draw,if_neg (by omega : j≠0),if_neg (by omega : j≠0)]
  exact p.long q (z.schema.bounds _ (by unfold supportSize;omega))

theorem SlotPlan.good (z : SlotPlan k b N) (p : Plane k b) (fit : k*b<n) :
    ExactShift.Good n (supportSize N (full k b) (thinSize k b)) (z.draw p n) := by
  have no (j) (hj : j<supportSize N (full k b) (thinSize k b)) :
      z.schema.embed p j ≠ SlideCore.corner n := by
    have h : inside (k*b) (z.schema.embed p j) := p.in_box (z.schema.bounds _ hj) (Nat.le_refl _)
    intro eq
    rw [eq] at h
    simp only [inside,SlideCore.corner] at h
    omega
  constructor
  · intro j hj
    unfold draw
    split
    · have := Nat.zero_le (k*b)
      simp only [inside,SlideCore.corner];omega
    exact p.in_box (z.schema.bounds _ hj) (Nat.le_of_lt fit)
  intro i j hi hj eq
  unfold draw at eq
  split at eq <;>split at eq
  · omega
  · exact False.elim (no j hj eq.symm)
  · exact False.elim (no i hi eq)
  exact z.schema.unique _ _ hi hj (p.one (z.schema.bounds _ hi) (z.schema.bounds _ hj) eq)

#print axioms SlotPlan.good
#print axioms SlotPlan.cost
end Rated
