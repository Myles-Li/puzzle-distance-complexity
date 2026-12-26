-- SPDX-License-Identifier: MIT
-- 横向相邻的两个格子视作一个位置。先按行，再按列把所有位置分成连续的组。
import HeatSize
import BasinVolume
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1300000

def slot (n i e : Nat) : XY :=
  ((i/(n/2)+1:Nat), (2*(i%(n/2))+1+e:Nat))
def left (n i : Nat) := slot n i 0
def right (n i : Nat) := slot n i 1

variable {n i j k l u v s r : Nat}

theorem adj (n i : Nat) : Adj (left n i) (right n i) := by
  refine .inl ⟨rfl,.inl ?_⟩
  simp [left,right,slot]
theorem unit (n i : Nat) : md (left n i) (right n i)=1 := by
  simp only [left,right,slot,md]
  omega
theorem apart (n i : Nat) : left n i≠right n i := by
  intro e
  have d := unit n i
  rw [e] at d
  simp [md] at d
theorem single (hu : u≤1) (hv : v≤1) (eq : slot n i u=slot n j v) : i=j := by
  simp only [slot,Prod.mk.injEq] at eq
  have q : i/(n/2)=j/(n/2) := by omega
  have t := Nat.mod_add_div i (n/2)
  rw [q] at t
  have x := Nat.mod_add_div j (n/2)
  omega

theorem before (big : 5≤n) (a : i<n/2*(n/2)) (e : Nat) :
    (slot n i e).1≤(Bottom.base n:Int) ∧ (slot n i e).1<(n:Int) := by
  have h := (Nat.div_lt_iff_lt_mul (show 0<n/2 by omega)).mpr a
  simp only [slot,Bottom.base]
  omega
theorem in_board (big : 5≤n) (a : i<n/2*(n/2)) (e : u≤1) :
    InBoard n (slot n i u) := by
  have h := before big a u
  have m := Nat.mod_lt i (show 0<n/2 by omega)
  have nn := Nat.zero_le (i/(n/2))
  simp only [slot,InBoard] at *
  omega
theorem no_blank (big : 5≤n) (a : i<n/2*(n/2)) (e : Nat) :
    (rowGoal n).2≠slot n i e := by
  intro b
  have p := congrArg Prod.fst b
  have q := before big a e
  simp only [rowGoal] at p
  omega

-- 前一组任意候选都严格早于后一组任意候选。
theorem advance_id (h : i<j) (a : u<s) (v : Nat) : i*s+u<j*s+v := by
  have b := Nat.mul_le_mul_right s h
  rw [Nat.succ_mul] at b
  omega
theorem fit_id (room : r*s≤n/2*(n/2)) (h : i<r) (a : u<s) : i*s+u<n/2*(n/2) :=
  Nat.lt_of_lt_of_le (advance_id h a 0) room

def turn (n i : Nat) := swap (left n i) (right n i)

theorem quiet {x : XY} (xs : x≠left n i) (ys : x≠right n i) :
    turn n i x=x := by simp [turn,swap,xs,ys]
theorem off (n : Nat) (h : i≠j) (v1 : v≤1) : turn n j (slot n i v)=slot n i v :=
  quiet (fun e => h (single v1 (by decide) e)) (fun e => h (single v1 (by decide) e))
theorem hit (n i : Nat) : turn n i (left n i)=right n i := by simp [turn,swap]
theorem sent (n i : Nat) : turn n i (right n i)=left n i := by
  simp [turn,swap,Ne.symm (apart n i)]

def paint (n s : Nat) (f : Nat → Nat) : Nat → XY → XY
  | 0, z => z
  | t+1, z => turn n (t*s+f t) (paint n s f t z)

def board (n s : Nat) (f : Nat → Nat) (t : Nat) : Normal n :=
  image (paint n s f t) (rowGoal n)

variable {f : Nat → Nat}

theorem inject (n s : Nat) (f : Nat → Nat) (k : Nat) {a b : XY}
    (eq : paint n s f k a=paint n s f k b) : a=b := by
  induction k with
  | zero => exact eq
  | succ k ih => exact ih (swap_inj.mp eq)

theorem later (n : Nat) (small : ∀ j, f j<s) (h : k≤i) (a : v≤1) :
    paint n s f k (slot n (i*s+u) v)=slot n (i*s+u) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paint,ih (by omega)]
    exact off n (Nat.ne_of_gt (advance_id (show k<i by omega) (small _) u)) a

theorem read (n : Nat) (small : ∀ j, f j<s) (h : i<k) (a : u<s) :
    paint n s f k (left n (i*s+u))=
    if u=f i then right n (i*s+u) else left n (i*s+u) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [paint]
    by_cases same : i=k
    · subst k
      have fixed : paint n s f i (left n (i*s+u))=left n (i*s+u) :=
        later n small (Nat.le_refl i) (by decide)
      rw [fixed]
      split
      · rename_i eq; rw [eq]; exact hit _ _
      rename_i ne
      exact off n (show i*s+u≠i*s+f i by omega) (by decide)
    rw [ih (by omega)]
    have p := Nat.ne_of_lt (advance_id (show i<k by omega) a (f k))
    split
    · exact off n p (by decide)
    exact off n p (by decide)

theorem rows (n s : Nat) (f : Nat → Nat) (k : Nat) (a : XY) :
    (paint n s f k a).1=a.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paint]
    unfold turn swap
    split
    · rename_i e; rw [←ih,e]; rfl
    split
    · rename_i e; rw [←ih,e]; rfl
    exact ih

theorem below (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ j, f j<s)
    (limit : k≤r) {a : XY} (low : (Bottom.base n:Int)<a.1) : paint n s f k a=a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [paint,ih (by omega)]
    apply quiet
    · intro eq
      rw [eq] at low
      have q := (before big (fit_id room limit (small k)) 0).1
      unfold left at low
      omega
    intro eq
    rw [eq] at low
    have q := (before big (fit_id room limit (small k)) 1).1
    unfold right at low
    omega

theorem ready (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ j, f j<s)
    (limit : k≤r) : Bottom.ready (board n s f k) := by
  constructor
  · apply below big room small limit
    simp only [Bottom.base,rowGoal]
    omega
  intro i h
  change (Bottom.base n:Int)<(paint n s f k ((rowGoal n).1 i)).1 at h
  rw [rows] at h
  exact below big room small limit h

#print axioms read
#print axioms ready
end Geo.Basin.Heat
