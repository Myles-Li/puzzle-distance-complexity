-- 逻辑地址分段。每个大箱带有四条定向线，槽零在下一步换成右下角。
import sparse.FramePlane
namespace Rated
open SlideCore SharedGrid Address
variable {n N k b i j t l r c w x D h v : Nat} {safe : Cell → Prop}

def course (t D x : Nat) := if t%2=0 then x else D-1-x
def onLane (D l i : Nat) := (i-1)/D=l
def laneCell (D i : Nat) :=
  let l := (i-1)/D
  (l/4,l%4,course (l%4) D ((i-1)%D))
def laneIx (D l x : Nat) := block D l (course (l%4) D x)+1

theorem course_lt (t : Nat) (xi : x<D) : course t D x < D := by unfold course;split <;>omega
theorem course_inv (t : Nat) (xi : x<D) : course t D (course t D x)=x := by
  unfold course;split <;>omega

theorem lane_value (xi : x<D) :
    laneCell D (laneIx D l x)=(l/4,l%4,x) := by
  simp only [laneCell,laneIx,Nat.add_sub_cancel,bdiv (course_lt _ xi),bmod (course_lt _ xi),
    course_inv _ xi]

theorem lane_ids (hi : 0<i) (bound : i≤4*k*D) :
    (laneCell D i).1<k ∧ (laneCell D i).2.1<4 ∧ (laneCell D i).2.2<D ∧
    laneIx D (block 4 (laneCell D i).1 (laneCell D i).2.1) (laneCell D i).2.2=i := by
  have dp : 0<D := by
    by_cases z : D=0
    · rw [z,Nat.mul_zero] at bound;omega
    omega
  have u := (Nat.div_lt_iff_lt_mul dp).mpr (show i-1<4*k*D by omega)
  have z := Nat.mod_lt (i-1) dp
  simp only [laneCell,laneIx,bmake,course_inv _ z]
  exact ⟨by omega,by omega,course_lt _ z,by omega⟩

theorem lane_one (hi : 0<i) (hj : 0<j) (ip : i≤4*k*D) (jp : j≤4*k*D)
    (eq : laneCell D i=laneCell D j) : i=j := by
  have a := (lane_ids hi ip).2.2.2
  have d := (lane_ids hj jp).2.2.2
  rw [eq] at a
  exact a.symm.trans d

def full (k b : Nat) := 4*k*(k*b)
def thinSize (k b : Nat) := 4*k*(k*(b-4))
def horAddr (k b i : Nat) :=
  let z := laneCell (k*b) i
  Address.row z.1 z.2.1 z.2.2
def verAddr (k b i : Nat) :=
  let z := laneCell (k*(b-4)) i
  Address.col z.1 z.2.1 z.2.2

theorem hor_on (hi : 0<i) (ip : i≤full k b) : Inside k b (horAddr k b i) := by
  obtain ⟨r,t,x,_⟩ := lane_ids hi ip
  exact ⟨r,t,x⟩
theorem ver_on (hi : 0<i) (ip : i≤thinSize k b) : Inside k b (verAddr k b i) := by
  obtain ⟨c,u,y,_⟩ := lane_ids hi ip
  exact ⟨c,u,y⟩

theorem hor_one (hi : 0<i) (hj : 0<j) (ip : i≤full k b) (jp : j≤full k b)
    (eq : horAddr k b i=horAddr k b j) : i=j := by
  apply lane_one hi hj ip jp
  simp only [horAddr,Address.row.injEq] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)

theorem ver_one (hi : 0<i) (hj : 0<j) (ip : i≤thinSize k b) (jp : j≤thinSize k b)
    (eq : verAddr k b i=verAddr k b j) : i=j := by
  apply lane_one hi hj ip jp
  simp only [verAddr,Address.col.injEq] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 eq.2.2)

structure SlotPlan (k b N : Nat) where
  cell : Nat → Cell
  valid : ∀ i, i≤N → inside (k*(b-4)) (cell i)
  one : Freight.Sep (N+1) cell

def SlotPlan.list (z : SlotPlan k b N) (i : Nat) :=
  if i≤N then ordinary (z.cell i).1 (z.cell i).2
  else if i≤N+full k b then horAddr k b (i-N)
  else verAddr k b (i-(N+full k b))

theorem SlotPlan.size (z : SlotPlan k b N) (hi : i<supportSize N (full k b) (thinSize k b)) :
    Inside k b (z.list i) := by
  unfold supportSize at hi
  unfold list
  split
  · rename_i h;exact z.valid _ h
  split
  · exact hor_on (by omega) (by omega)
  exact ver_on (by omega) (by omega)

theorem SlotPlan.sep (z : SlotPlan k b N) :
    Freight.Sep (supportSize N (full k b) (thinSize k b)) z.list := by
  intro i j hi hj eq
  unfold supportSize at hi hj
  unfold list at eq
  split at eq <;> split at eq <;> try split at eq
  all_goals try split at eq
  all_goals try contradiction
  · simp only [ordinary.injEq] at eq
    exact z.one i j (by omega) (by omega) (Prod.ext eq.1 eq.2)
  · have := hor_one (k:=k) (b:=b) (by omega) (by omega) (by omega) (by omega) eq
    omega
  have := ver_one (k:=k) (b:=b) (by omega) (by omega) (by omega) (by omega) eq
  omega

def SlotPlan.schema (z : SlotPlan k b N) : Schema k b N (full k b) (thinSize k b) :=
  ⟨z.list,fun _ h => z.size h,z.sep,fun _ e => ⟨_,_,if_pos e⟩⟩

#print axioms SlotPlan.schema
end Rated
