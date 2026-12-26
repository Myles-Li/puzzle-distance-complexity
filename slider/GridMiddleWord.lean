-- SPDX-License-Identifier: MIT
import GridDuoRead

/-!
中心码的前半为 d 个原字，后半为 d 个逐位取反的原字。
以 q*d 表示半长，使追加一整份与 cat 定义相合。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q d : Nat}

abbrev width (q d : Nat) := q*d+q*d
abbrev Code (q d : Nat) := Bits (width q d)

theorem size_width (q d : Nat) : width q d=2*d*q := by
  rw [width,Nat.mul_assoc,Nat.mul_comm d q,Nat.two_mul]

def base (i : Fin (q*d)) : Fin q :=
  ⟨i.val%q,Nat.mod_lt _ (by
    by_cases z : q=0
    · have h := i.isLt
      simp [z] at h
      omega
    omega)⟩

def copies (d : Nat) (x : Bits q) : Bits (q*d) := fun i => x (base i)
def anti (x : Bits q) : Bits q := fun i => !(x i)
def center (d : Nat) (x : Bits q) : Code q d := cat (copies d x) (anti (copies d x))

theorem copies_succ (d : Nat) (x : Bits q) :
    copies (d+1) x=cat (copies d x) x := by
  funext i
  by_cases lo : i.val<q*d
  · rw [cat,dif_pos lo]
    rfl
  rw [cat,dif_neg lo,copies]
  apply congrArg x
  apply Fin.ext
  change i.val%q=i.val-q*d
  have a : i.val<q*d+q := i.isLt
  have small : i.val-q*d<q := by omega
  have t := Nat.add_mul_mod_self_left (i.val-q*d) q d
  rw [show i.val-q*d+q*d=i.val by omega,Nat.mod_eq_of_lt small] at t
  exact t

theorem copies_dist (d : Nat) (x y : Bits q) :
    distance (copies d x) (copies d y)=d*distance x y := by
  induction d with
  | zero =>
    rw [Nat.zero_mul]
    have eq : copies 0 x=copies 0 y := funext fun i => Fin.elim0 i
    exact ham_zero.mpr eq
  | succ d ih => rw [copies_succ,copies_succ,distance_cat,ih,Nat.succ_mul]

theorem anti_dist (x y : Bits q) : distance (anti x) (anti y)=distance x y := by
  have e : miss (anti x) (anti y)=miss x y := by
    funext i
    simp only [anti,miss]
    cases x i <;> cases y i <;> rfl
  rw [distance,distance,e]

theorem separation (d : Nat) (x y : Bits q) :
    distance (center d x) (center d y)=2*d*distance x y := by
  rw [center,center,distance_cat,anti_dist,copies_dist,Nat.mul_assoc,Nat.two_mul]

theorem anti_pair (x : Bits q) (b : Bool) :
    distance x (fun _ => b) + distance (anti x) (fun _ => b)=q := by
  unfold distance SwitchCost.count
  rw [←total_add]
  refine Eq.trans ?_ (total_one q)
  apply congrArg (total q)
  funext i
  simp only [miss,anti]
  cases b <;> cases x i <;> rfl

theorem central (d : Nat) (x : Bits q) (b : Bool) :
    distance (center d x) (fun _ => b)=d*q := by
  have const : (fun _ : Fin (width q d) => b)=
      cat (fun _ : Fin (q*d) => b) (fun _ : Fin (q*d) => b) := by
    funext i
    simp [cat]
  rw [const,center,distance_cat,anti_pair,Nat.mul_comm]

def primary (hd : 1≤d) (i : Fin q) : Fin (q*d) :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right _ hd)⟩

def start (hd : 1≤d) (i : Fin q) : Fin (width q d) := leftIdx _ (primary hd i)
def read (hd : 1≤d) (w : Code q d) : Bits q := fun i => w (start hd i)
def Matched (hd : 1≤d) (w : Code q d) := w=center d (read hd w)

theorem read_center (hd : 1≤d) (x : Bits q) : read hd (center d x)=x := by
  funext i
  rw [read,start,center,catL,copies]
  exact congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem fits (hd : 1≤d) (x : Bits q) : Matched hd (center d x) := by
  rw [Matched,read_center]

theorem injective (hd : 1≤d) {x y : Bits q} (e : center d x=center d y) : x=y :=
  (read_center hd x).symm.trans ((congrArg (read hd) e).trans (read_center hd y))

theorem apart (hd : 1≤d) {u v : Code q d}
    (a : Matched hd u) (b : Matched hd v) (e : u≠v) :
    2*d≤distance u v := by
  have ne : read hd u≠read hd v :=
    fun f => e (a.trans ((congrArg (center d) f).trans b.symm))
  have pos : 1≤distance (read hd u) (read hd v) := by
    have : distance (read hd u) (read hd v)≠0 := fun z => ne (ham_zero.mp z)
    omega
  have val : distance u v=2*d*distance (read hd u) (read hd v) :=
    calc
      distance u v=distance (center d (read hd u)) (center d (read hd v)) :=
        (congrArg (fun t => distance t v) a).trans (congrArg (distance _) b)
      _ = _ := separation _ _ _
  rw [val]
  exact Nat.le_mul_of_pos_right _ pos

#print axioms copies_succ
#print axioms separation
#print axioms central
#print axioms read_center
#print axioms apart

end Grid.Duo.Middle
