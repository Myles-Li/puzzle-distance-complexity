/-
SPDX-License-Identifier: MIT
真实方盘上任意编号子集的逆序下界。每个无序标签对只计算一次。
纵向用行优先、横向用列优先，每种允许内部正读或反读。
-/
import BoardSearch
import BoxBound
open ClearRows Parking
namespace OptimalSearch
namespace Sliding
set_option maxHeartbeats 750000

def disagree (x y t u : Int) :=
  if (x<y ∧ u<t) ∨ (y<x ∧ t<u) then 1 else 0

theorem disagree_symm (x y t u : Int) :
    disagree x y t u=disagree y x u t := by
  unfold disagree; split <;> split <;> omega

def inner (x y z : Int) := decide ((x<z ∧ z<y) ∨ (y<z ∧ z<x))

theorem crossing (x y z a b : Int) (_old : x≠z) (new : y≠z) :
    disagree x z a b ≤ disagree y z a b + (if inner x y z then 1 else 0) := by
  unfold disagree
  simp only [inner,decide_eq_true_eq]
  split <;> split <;> split <;> omega

variable {T : Type}

def pairFee (f g : T → Int) (i j : T) := disagree (f i) (f j) (g i) (g j)
def rowFee (f g : T → Int) (i : T) : List T → Nat
  | [] => 0
  | j::l => pairFee f g i j + rowFee f g i l
def inv (f g : T → Int) : List T → Nat
  | [] => 0
  | i::l => rowFee f g i l + inv f g l

theorem row_zero (f : T → Int) (i : T) (l : List T) :
    rowFee f f i l=0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [rowFee,pairFee,disagree,ih]
    split <;> omega

theorem inv_zero (f : T → Int) (l : List T) : inv f f l=0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [inv,row_zero,ih]

variable {f f' g : T → Int} {i j : T} {l : List T} {mark : T → Bool}

theorem row_keep (g : T → Int) (base : f i=f' i)
    (same : ∀ j, j∈l → f j=f' j) : rowFee f g i l=rowFee f' g i l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [rowFee,rowFee,ih (fun k h => same k (by simp [h]))]
    simp only [pairFee,base,same j (by simp)]

theorem inv_keep (g : T → Int) (same : ∀ j, j∈l → f j=f' j) :
    inv f g l=inv f' g l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have sub : ∀ k, k∈l → f k=f' k := fun k h => same k (by simp [h])
    rw [inv,inv,ih sub,row_keep g (same j (by simp)) sub]

theorem row_main (other : i∉l)
    (step : ∀ j, j≠i → pairFee f g i j ≤ pairFee f' g i j + (if mark j then 1 else 0)) :
    rowFee f g i l ≤ rowFee f' g i l + (l.filter mark).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    have ne : j≠i := fun h => other (by simp [h])
    have rest := ih (fun h => other (by simp [h]))
    have head := step j ne
    rw [rowFee,rowFee,List.filter_cons]
    by_cases m : mark j=true
    · rw [if_pos m,List.length_cons]
      rw [if_pos m] at head
      omega
    · rw [if_neg m]
      rw [if_neg m] at head
      omega

theorem row_other (ne : j≠i) (d : Distinct l)
    (unchanged : ∀ a, a≠i → f a=f' a)
    (step : ∀ a, a≠i → pairFee f g i a ≤ pairFee f' g i a + (if mark a then 1 else 0)) :
    rowFee f g j l ≤ rowFee f' g j l + (if mark j then 1 else 0) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := d
    rw [rowFee,rowFee]
    by_cases e : a=i
    · subst a
      have eq : rowFee f g j l=rowFee f' g j l :=
        row_keep g (unchanged j ne) (fun z hz => unchanged z (fun e => fresh (e ▸ hz)))
      have head := step j ne
      unfold pairFee at head ⊢
      rw [disagree_symm (f j),disagree_symm (f' j),eq]
      omega
    · have eq : pairFee f g j a=pairFee f' g j a := by
        simp only [pairFee,unchanged j ne,unchanged a e]
      rw [eq]
      have := ih tail
      omega

theorem inv_change (d : Distinct l)
    (unchanged : ∀ a, a≠i → f a=f' a)
    (step : ∀ a, a≠i → pairFee f g i a ≤ pairFee f' g i a + (if mark a then 1 else 0)) :
    inv f g l ≤ inv f' g l + (l.filter mark).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := d
    rw [inv,inv,List.filter_cons]
    by_cases e : j=i
    · subst j
      have eq : inv f g l=inv f' g l :=
        inv_keep g (fun z hz => unchanged z (fun e => fresh (e ▸ hz)))
      have head := row_main (mark:=mark) fresh step
      split
      · rw [List.length_cons]; omega
      · omega
    · have rest := ih tail
      have head := row_other (f:=f) (f':=f') e tail unchanged step
      by_cases m : mark j=true
      · rw [if_pos m,List.length_cons]
        rw [if_pos m] at head
        omega
      · rw [if_neg m]
        rw [if_neg m] at head
        omega

-- 秩在一条读序中等于主坐标乘 n，再加或减次坐标，常数偏移不影响比较。
def mainAxis (v : Bool) (p : Pos) := if v then p.1 else p.2
def rank (n : Nat) (v rev : Bool) (p : Pos) : Int :=
  mainAxis v p * (n:Int) + (if rev then -mainAxis (!v) p else mainAxis (!v) p)

theorem in_axis {n : Nat} {p : Pos} (hp : InBoard n p) (v : Bool) :
    1≤mainAxis v p ∧ mainAxis v p≤n := by
  cases v <;> simp [mainAxis] <;> unfold InBoard at hp <;> omega

variable {n : Nat} {p q : Pos}

theorem rank_lt (v rev : Bool) (hp : InBoard n p) (hq : InBoard n q)
    (h : mainAxis v p < mainAxis v q) : rank n v rev p < rank n v rev q := by
  have e := Int.mul_le_mul_of_nonneg_right
    (show mainAxis v p + 1 ≤ mainAxis v q by omega) (show (0:Int)≤n by omega)
  rw [Int.add_mul,Int.one_mul] at e
  have a := in_axis hp (!v)
  have b := in_axis hq (!v)
  unfold rank
  split <;> omega

theorem rank_injective (v rev : Bool) (hp : InBoard n p) (hq : InBoard n q)
    (e : rank n v rev p = rank n v rev q) : p=q := by
  have eq : mainAxis v p = mainAxis v q := by
    by_cases lt : mainAxis v p < mainAxis v q
    · have := rank_lt v rev hp hq lt; omega
    by_cases gt : mainAxis v q < mainAxis v p
    · have := rank_lt v rev hq hp gt; omega
    omega
  have eq' : mainAxis (!v) p = mainAxis (!v) q := by
    unfold rank at e
    rw [eq] at e
    split at e <;> omega
  cases v
  · exact Prod.ext eq' eq
  · exact Prod.ext eq eq'

def width (n : Nat) (v : Bool) (p q : Pos) : Nat :=
  if vertical p q=v then n-1 else 0

theorem span_rank (n : Nat) (v rev : Bool) (adj : Adj p q) :
    rank n v rev p ≤ rank n v rev q + (width n v p q:Int)+1 ∧
    rank n v rev q ≤ rank n v rev p + (width n v p q:Int)+1 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [Adj] at adj
  rcases adj with ⟨e,lt|gt⟩|⟨e,lt|gt⟩
  · subst c; subst d
    cases v <;> cases rev <;> simp [rank,mainAxis,width,vertical,Int.add_mul] <;> omega
  · subst c; subst b
    cases v <;> cases rev <;> simp [rank,mainAxis,width,vertical,Int.add_mul] <;> omega
  · subst d; subst c
    cases v <;> cases rev <;> simp [rank,mainAxis,width,vertical,Int.add_mul,
      show a≠a+1 by omega] <;> omega
  · subst d; subst a
    cases v <;> cases rev <;> simp [rank,mainAxis,width,vertical,Int.add_mul,
      show c+1≠c by omega] <;> omega

def keys (n : Nat) (v rev : Bool) (x : Box T) : T → Int :=
  fun j => rank n v rev (x.1 j)

def crossed (n : Nat) (v rev : Bool) (x y : Box T) (j : T) : Bool :=
  inner (rank n v rev y.2) (rank n v rev x.2) (keys n v rev x j)

variable {x y t : Box T}

theorem crossed_count (v rev : Bool) (d : Distinct l)
    (e : RealEdge n x y) :
    (l.filter (crossed n v rev x y)).length ≤ width n v x.2 y.2 := by
  have span := span_rank n v rev e.2.2.1
  let start := min (rank n v rev y.2) (rank n v rev x.2) + 1
  have maxCount := capacity _ (filt_distinct (crossed n v rev x y) d)
    (fun j => keys n v rev x j-start) (width n v x.2 y.2) (by omega)
  have bounded : ((l.filter (crossed n v rev x y)).length:Int) ≤ width n v x.2 y.2 := by
    apply maxCount
    · intro j hj
      have hh := (filt_mem hj).2
      simp only [crossed,inner,decide_eq_true_eq] at hh
      dsimp only [start]
      omega
    · intro a _ b _ eq
      change keys n v rev x a-start = keys n v rev x b-start at eq
      apply e.1.unique
      apply rank_injective v rev (e.1.labeled a) (e.1.labeled b)
      change keys n v rev x a = keys n v rev x b
      omega
  omega

theorem rank_fixed (v rev : Bool) (e : RealEdge n x y) (hit : x.1 i=y.2) (ne : j≠i) :
    keys n v rev x j=keys n v rev y j := by
  have miss : x.1 j≠y.2 := fun eq => ne (e.1.unique j i (eq.trans hit.symm))
  simp [keys,e.2.2.2.1,scatter,miss]

theorem rank_changed (v rev : Bool) (e : RealEdge n x y) (hit : x.1 i=y.2) :
    keys n v rev y i=rank n v rev x.2 := by
  simp [keys,e.2.2.2.1,scatter,hit]

theorem shifted_pair (v rev : Bool) (g : T → Int) (e : RealEdge n x y)
    (hit : x.1 i=y.2) (j : T) (ne : j≠i) :
    pairFee (keys n v rev x) g i j ≤ pairFee (keys n v rev y) g i j +
      (if crossed n v rev x y j then 1 else 0) := by
  have ineq : rank n v rev y.2 ≠ keys n v rev x j := by
    intro eq
    have h := rank_injective v rev e.2.1 (e.1.labeled j) eq
    exact ne (e.1.unique j i (h.symm.trans hit.symm))
  have ineq' : rank n v rev x.2 ≠ keys n v rev x j := by
    intro eq
    have h := rank_injective v rev e.1.blank (e.1.labeled j) eq
    exact e.1.apart j h.symm
  have hx : keys n v rev x i=rank n v rev y.2 := congrArg (rank n v rev) hit
  unfold pairFee
  rw [hx,rank_changed v rev e hit,← rank_fixed v rev e hit ne]
  exact crossing _ _ _ _ _ ineq ineq'

variable [DecidableEq T]

theorem one_read (v rev : Bool) (g : T → Int) (d : Distinct l) (e : RealEdge n x y)
    (hit : x.1 i=y.2) :
    inv (keys n v rev x) g l ≤ inv (keys n v rev y) g l +
      (if i∈l then width n v x.2 y.2 else 0) := by
  by_cases selected : i∈l
  · rw [if_pos selected]
    have w := inv_change (mark:=crossed n v rev x y) (f:=keys n v rev x)
      (f':=keys n v rev y) d (fun _ ne => rank_fixed v rev e hit ne)
      (shifted_pair v rev g e hit)
    exact Nat.le_trans w (Nat.add_le_add_left (crossed_count v rev d e) _)
  · rw [if_neg selected,Nat.add_zero]
    have keep : inv (keys n v rev x) g l=inv (keys n v rev y) g l :=
      inv_keep g (fun j hj => rank_fixed v rev e hit (fun eq => selected (eq ▸ hj)))
    exact Nat.le_of_eq keep

def inversions (n : Nat) (labels : List T) (t : Box T) (v : Bool) (x : Box T) :=
  max (inv (keys n v false x) (keys n v false t) labels)
      (inv (keys n v true x) (keys n v true t) labels)

theorem at_target (n : Nat) (l : List T) (t : Box T) (v : Bool) :
    inversions n l t v t=0 := by
  simp [inversions,inv_zero]

theorem one_axis (v : Bool) (t : Box T) (d : Distinct l)
    (e : RealEdge n x y) (hit : x.1 i=y.2) :
    inversions n l t v x ≤ inversions n l t v y +
      (if i∈l then width n v x.2 y.2 else 0) := by
  have a := one_read v false (keys n v false t) d e hit
  have b := one_read v true (keys n v true t) d e hit
  unfold inversions
  omega

-- 直接验证所有投影和整盘双轴逆序的兼容性。
theorem support_inversions (n : Nat) (d : Distinct l) (t : Box T) :
    Supports (RealEdge n) project (rule n) (inversions n l t) (n-1) := by
  intro x y e
  obtain ⟨a,proj⟩ := simulate n x y e
  have axis : a.2 = vertical x.2 y.2 := (proj []).2.2.2.2.1
  refine ⟨a,proj,?_⟩
  intro v
  obtain ⟨i,hit⟩ := e.2.2.2.2
  have w := one_axis v t d e hit
  rw [axis]
  unfold width at w
  by_cases hv : vertical x.2 y.2=v
  · rw [if_pos hv,Nat.mul_one]
    rw [if_pos hv] at w
    split at w <;> omega
  · rw [if_neg hv,Nat.mul_zero]
    simp [hv] at w
    exact Nat.le_trans w (Nat.le_of_eq (Nat.zero_add _).symm)

noncomputable def Q (n b : Nat) (labels : List T) (t x : Box T) :=
  joint project (rule n) b (inversions n labels t) (n-1) x t

theorem Q_admissible (n b : Nat) (d : Distinct l) (t : Box T) :
    Admissible (RealEdge n) (Q n b l t) 1 t :=
  joint_admissible (support_inversions n d t) (at_target n l t) b

theorem Q_consistent (b : Nat) (d : Distinct l) (e : RealEdge n x y)
    {D : Nat} (sol : Walk (RealEdge n) y D t) :
    Q n b l t x ≤ Q n b l t y+1 :=
  joint_consistent (support_inversions n d t) (at_target n l t) b e sol

theorem Q_weighted (n b scale : Nat) (d : Distinct l)
    (family : List (Group T)) (ok : Allocated family b scale)
    {D : Nat} (sol : Walk (RealEdge n) x D t) :
    total (family.map (projected project (rule n) x t)) ≤ scale*Q n b l t x :=
  weighted_joint (path_feasible (support_inversions n d t) (at_target n l t) sol b)
    family ok

#print axioms crossed_count
#print axioms one_axis
#print axioms support_inversions
#print axioms Q_admissible
#print axioms Q_consistent
#print axioms Q_weighted
end Sliding
end OptimalSearch
