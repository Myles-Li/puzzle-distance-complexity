/-
SPDX-License-Identifier: MIT
用矩形容量逐层求和。只需整数大小界，不依赖在全部目标坐标上再枚举一次。
-/
import Start
import MixedBound
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1100000
variable {T : Type} {n p k : Nat} {x : Box T} {l : List T}

abbrev num (l : List T) (f : T → Bool) := (l.filter f).length

theorem num_le (l : List T) {f g : T → Bool} (sub : ∀ i, i∈l → f i=true → g i=true) :
    num l f ≤ num l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have rel := sub i (by simp)
    have rest := ih (fun j hj => sub j (by simp [hj]))
    unfold num at *
    cases e : f i <;> cases h : g i <;> simp [List.filter,e,h] at rel ⊢ <;> omega

theorem num_cover (l : List T) {f g u : T → Bool}
    (sub : ∀ i, i∈l → f i=true → g i=true ∨ u i=true) :
    num l f ≤ num l g + num l u := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have rel := sub i (by simp)
    have rest := ih (fun j hj => sub j (by simp [hj]))
    unfold num at *
    cases e : f i <;> cases h : g i <;> cases j : u i <;>
      simp [List.filter,e,h,j] at rel ⊢ <;> omega

theorem num_all (l : List T) {f g u : T → Bool}
    (sub : ∀ i, i∈l → f i=true ∨ g i=true ∨ u i=true) :
    l.length ≤ num l f + num l g + num l u := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have rel := sub i (by simp)
    have rest := ih (fun j hj => sub j (by simp [hj]))
    unfold num at *
    cases e : f i <;> cases h : g i <;> cases j : u i <;>
      simp [List.filter,e,h,j] at rel ⊢ <;> omega

theorem num_either (l : List T) {f g : T → Bool}
    (sub : ∀ i, i∈l → f i=true ∨ g i=true) :
    l.length ≤ num l f + num l g := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have rel := sub i (by simp)
    have rest := ih (fun j hj => sub j (by simp [hj]))
    unfold num at *
    cases e : f i <;> cases h : g i <;> simp [List.filter,e,h] at rel ⊢ <;> omega

def strip (x : Box T) (v : Bool) (r : Int) (w : Nat) (i : T) :=
  decide (r ≤ mainAxis v (x.1 i) ∧ mainAxis v (x.1 i) < r+(w:Int))

theorem strip_cap (ok : Proper n x.1 x.2) (d : Distinct l) (v : Bool) (r : Int) (w : Nat) :
    num l (strip x v r w) ≤ n*w := by
  have bound (i : T) := ok.labeled i
  unfold InBoard at bound
  cases v
  · have c := bound_rect (o:=(1,r)) (height:=n) (width:=w) (by omega) (by omega)
      ok l d (strip x false r w) (by
        intro i hi
        have := bound i
        simp [strip,mainAxis] at hi
        unfold rectangle; dsimp only; omega)
    rw [←Int.ofNat_mul] at c
    exact Int.ofNat_le.mp c
  · have c := bound_rect (o:=(r,1)) (height:=w) (width:=n) (by omega) (by omega)
      ok l d (strip x true r w) (by
        intro i hi
        have := bound i
        simp [strip,mainAxis] at hi
        unfold rectangle; dsimp only; omega)
    rw [Int.mul_comm,←Int.ofNat_mul] at c
    exact Int.ofNat_le.mp c

theorem strip_floor (ok : Proper n x.1 x.2) (d : Distinct l)
    (full : l.length+1=n*n) (v : Bool) (r w : Nat) (room : r+w≤n) :
    n*w ≤ num l (strip x v ((r:Int)+1) w) + 1 := by
  have part : l.length ≤ num l (strip x v ((r:Int)+1) w) + num l (strip x v 1 r)
      + num l (strip x v ((r:Int)+1+w) (n-(r+w))) := by
    apply num_all
    intro i _
    have := in_axis (ok.labeled i) v
    simp only [strip,decide_eq_true_eq]
    omega
  have bot := strip_cap ok d v 1 r
  have top := strip_cap ok d v ((r:Int)+1+w) (n-(r+w))
  have eq := congrArg (fun a => n*a) (Nat.sub_add_cancel room)
  dsimp only at eq
  rw [Nat.mul_add,Nat.mul_add] at eq
  omega

def trunc (f : T → Nat) (k : Nat) (i : T) := min k (f i)
def tall (f : T → Nat) (k : Nat) (i : T) := decide (k<f i)

theorem trunc_next (l : List T) (f : T → Nat) (k : Nat) :
    total (l.map (trunc f (k+1))) = total (l.map (trunc f k)) + num l (tall f k) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold num at *
    simp only [List.map_cons,total,ih,List.filter_cons,tall,decide_eq_true_eq]
    split <;> simp only [List.length_cons,trunc] <;> omega

def mid (v : Bool) (x : Box T) (c : Int) (i : T) := (mainAxis v (x.1 i)-c).natAbs

-- 离中心线严格不超过 j 的点最多占 2j+1 条线。
theorem mid_floor (ok : Proper n x.1 x.2) (d : Distinct l)
    (v : Bool) (c : Int) (k : Nat) :
    k*l.length ≤ total (l.map (mid v x c)) + n*k*k := by
  have loop (j : Nat) :
      j*l.length ≤ total (l.map (trunc (mid v x c) j)) + n*j*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have part : l.length ≤ num l (tall (mid v x c) j) +
          num l (strip x v (c-j) (2*j+1)) := by
        apply num_either
        intro i _
        simp only [tall,mid,strip,decide_eq_true_eq]
        omega
      have cap := strip_cap ok d v (c-j) (2*j+1)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm n 2] at cap
      rw [trunc_next,Nat.succ_mul,Nat.mul_succ n,Nat.mul_succ,Nat.add_mul]
      omega
  have pass := total_mono (trunc (mid v x c) k) (mid v x c) l (fun i _ => Nat.min_le_right _ _)
  exact Nat.le_trans (loop k) (Nat.add_le_add_right pass _)

def center (n : Nat) (i : Tile n) : Bool :=
  decide ((n:Int)/4 < i.val.1 ∧ i.val.1 ≤ 3*((n:Int)/4))

def exception (p : Nat) (i : Tile n) := special p i.val.1

theorem exceptional (h : Size n p) :
    num (labels n) (exception p) ≤ n*(3*p+1) := by
  have hn := h.large
  apply Nat.le_trans _ (strip_cap (start_ok (n:=n) (by omega)) (labels_distinct n) true 1 (3*p+1))
  apply num_le
  intro i _ hi
  simp only [exception,special,decide_eq_true_eq] at hi
  simp only [strip,start,mainAxis,decide_eq_true_eq,↓reduceIte]
  omega

theorem initial_axis_floor (h : Size n p) (v : Bool) :
    1024 * total ((labels n).map (axis v (start n) (goal n p))) ≥
      511*(n*n*n) - 1024*n := by
  have hn := h.large
  have hm := h.mult
  have src := start_ok (n:=n) (by omega)
  have dst := goal_ok h
  let l := labels n
  let c := (n:Int)/2
  let bad := fun (i : Tile n) => if exception p i then n else 0
  have bound (i : Tile n) (_hi : i∈l) :
      mid v (start n) c i + mid v (goal n p) c i ≤
      axis v (start n) (goal n p) i + bad i := by
    have a := in_axis (src.labeled i) v
    have b := in_axis (dst.labeled i) v
    by_cases e : exception p i=true
    · simp only [mid,c,bad,if_pos e]
      omega
    · have sp : special p i.val.1 ≠ true := e
      have r := cross h i
      have t := (tau_spec h i.property.1.2.2).2.2.1
      cases v <;> simp [axis,mdV,mdH,budgetH,mid,c,mainAxis,start,goal,send,bad,e,sp] at r ⊢ <;> omega
  have pay := total_mono _ _ l bound
  rw [total_add,total_add,fixed_charge l (exception p) bad n (fun _ => rfl)] at pay
  have lo := mid_floor src (labels_distinct n) v c (n/2)
  have hi := mid_floor dst (labels_distinct n) v c (n/2)
  have two : 2*(n/2)=n := by omega
  have full := labels_size (n:=n) (by omega)
  have len := congrArg (fun z => (n/2)*z) full
  dsimp only at len
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (n/2) (n*n)] at len
  have eq := congrArg (fun z => n*n*z) two
  dsimp only at eq
  rw [Nat.mul_left_comm _ 2] at eq
  have eq' := congrArg (fun z => n*z*(n/2)) two
  dsimp only at eq'
  rw [Nat.mul_left_comm _ 2,Nat.mul_assoc 2] at eq'
  have few : 1024*(3*p+1) ≤ n := by have := h.bands; omega
  have lost := Nat.mul_le_mul_left (n*n) few
  rw [Nat.mul_left_comm _ 1024,Nat.mul_assoc n n (3*p+1)] at lost
  have less := Nat.mul_le_mul_left n (exceptional h)
  change total ((labels n).map (mid v (start n) c)) + total ((labels n).map (mid v (goal n p) c)) ≤
    total ((labels n).map (axis v (start n) (goal n p))) + n*((labels n).filter (exception p)).length at pay
  unfold num at less
  omega

#print axioms initial_axis_floor
end OptimalSearch.Sliding.Hard
