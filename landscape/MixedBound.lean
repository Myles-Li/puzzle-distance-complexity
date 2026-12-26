/-
SPDX-License-Identifier: MIT
在一个轴上挑选任意子集计算逆序，未选牌的同轴位移仍按曼哈顿和收费。
两轴的子集无须互斥。一步只会被一个轴上的一种费用计入。
-/
import Inversion
import EndpointKey
open ClearRows Parking
namespace OptimalSearch.Sliding
set_option maxHeartbeats 900000
variable {T : Type} {n g : Nat} {x y s t : Box T} {l : List T}

def axis (v : Bool) (x t : Box T) := if v then mdV x t else mdH x t

theorem total_eq_on {A : Type} {f g : A → Nat} {l : List A}
    (h : ∀ i, i∈l → f i=g i) : total (l.map f)=total (l.map g) :=
  Nat.le_antisymm (total_mono f g l (fun i e => Nat.le_of_eq (h i e)))
    (total_mono g f l (fun i e => Nat.le_of_eq (h i e).symm))

theorem total_split {A : Type} (l : List A) (f : A → Nat) (b : A → Bool) :
    total (l.map f) = total ((l.filter b).map f)+total ((l.filter (fun i => !(b i))).map f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : b i <;> simp [List.filter,e,total,ih] <;> omega

theorem total_nil {A : Type} (l : List A) (f : A → Nat)
    (zero : ∀ i, f i=0) : total (l.map f)=0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total,ih,zero]

theorem axis_const (v : Bool) (l : List T) (t : Box T)
    (e : RealEdge n x y)
    (no : vertical x.2 y.2≠v ∨ ∀ j, j∈l → x.1 j≠y.2) :
    total (l.map (axis v x t))=total (l.map (axis v y t)) := by
  apply total_eq_on
  intro i hi
  by_cases moved : x.1 i=y.2
  · have notAxis := no.resolve_right (fun he => he _ hi moved)
    have adj := e.2.2.1
    unfold Adj at adj
    have now : y.1 i=x.2 := by simp [e.2.2.2.1,scatter,moved]
    cases v
    · have eq : x.2.2=y.2.2 := by simp [vertical] at notAxis; omega
      simp [axis,mdH,budgetH,now,moved,eq]
    · have eq : x.2.1=y.2.1 := by simp [vertical] at notAxis; omega
      simp [axis,mdV,now,moved,eq]
  · have same : y.1 i=x.1 i := by simp [e.2.2.2.1,scatter,moved]
    cases v <;> simp [axis,mdV,mdH,budgetH,same]

def bill (n : Nat) (v : Bool) (l : List T) (keep : T → Bool) (t x : Box T) :=
  inversions n (l.filter keep) t v x +
  (n-1)*total ((l.filter (fun i => !(keep i))).map (axis v x t))

theorem bill_target (n : Nat) (v : Bool) (l : List T) (keep : T → Bool) (t : Box T) :
    bill n v l keep t t=0 := by
  have zero (i : T) : axis v t t i=0 := by cases v <;> simp [axis,mdV,mdH,budgetH]
  simp [bill,at_target,total_nil _ _ zero]

variable [DecidableEq T]

theorem bill_step (v : Bool) (d : Distinct l) (keep : T → Bool) (t : Box T)
    (e : RealEdge n x y) :
    bill n v l keep t x ≤ bill n v l keep t y + width n v x.2 y.2 := by
  obtain ⟨i,hit⟩ := e.2.2.2.2
  have jj := one_axis v t (filt_distinct keep d) e hit
  let outside := l.filter (fun j => !(keep j))
  have sep : i ∈ l.filter keep → ∀ j, j∈outside → x.1 j≠y.2 := by
    intro h j hj hhit
    have eq := e.1.unique j i (hhit.trans hit.symm)
    subst j
    have fact : (!(keep i))=true := (filt_mem hj).2
    simp [(filt_mem h).2] at fact
  unfold bill
  by_cases inK : i∈l.filter keep
  · have eq := axis_const v outside t e (Or.inr (sep inK))
    dsimp only [outside] at eq
    rw [eq]; rw [if_pos inK] at jj
    omega
  rw [if_neg inK] at jj
  by_cases hv : vertical x.2 y.2=v
  · have ax := edge_axes n outside (filt_distinct _ d) x y t e
    have step : total (outside.map (axis v x t))≤total (outside.map (axis v y t))+1 := by
      cases v
      · exact ax.2
      · exact ax.1
    have p := Nat.mul_le_mul_left (n-1) step
    rw [Nat.mul_succ] at p
    dsimp only [outside] at p
    rw [width,if_pos hv]
    omega
  · have eq := axis_const v outside t e (Or.inl hv)
    dsimp only [outside] at eq
    rw [eq]; omega

theorem mixed_lower (d : Distinct l) (V H : T → Bool)
    (run : Walk (RealEdge n) s g t) :
    bill n true l V t s + bill n false l H t s ≤ (n-1)*g := by
  have follow {a : Nat} {z : Box T} (path : Walk (RealEdge n) s a z) :
      bill n true l V t s + bill n false l H t s ≤
      bill n true l V t z + bill n false l H t z + (n-1)*a := by
    induction path with
    | root => simp
    | @snoc k x y _ e ih =>
      have u := bill_step true d V t e
      have v := bill_step false d H t e
      rw [Nat.mul_succ]
      cases h : vertical x.2 y.2 <;> simp [width,h] at u v <;> omega
  have h := follow run
  rw [bill_target,bill_target,Nat.zero_add] at h
  exact h

-- 必要的额外费用可来自单独一个轴。结论写成未取整形式，避免多余的向下取整。
theorem central_lower (hn : 2≤n) (d : Distinct l) (V : T → Bool)
    (run : Walk (RealEdge n) s g t)
    (extra : 16*inversions n (l.filter V) t true s ≥
      (n-1)*(16*total ((l.filter V).map (mdV s t))+n*n)) :
    16*(total (l.map (mdV s t))+total (l.map (mdH s t))) + n*n ≤ 16*g := by
  have low := mixed_lower d V (fun _ => false) run
  have split := total_split l (mdV s t) V
  have eq (xs : List T) : (xs.filter (fun _ => true))=xs := by
    induction xs with
    | nil => rfl
    | cons i l ih => simp [List.filter,ih]
  unfold bill at low
  simp only [axis,Bool.false_eq_true,↓reduceIte,Bool.not_false,eq] at low
  apply Nat.le_of_mul_le_mul_left (c:=n-1) _ (by omega)
  rw [split]
  simp only [Nat.mul_add,Nat.mul_left_comm (n-1) 16] at extra ⊢
  omega

#print axioms mixed_lower
#print axioms central_lower
end OptimalSearch.Sliding
