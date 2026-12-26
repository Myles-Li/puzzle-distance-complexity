-- SPDX-License-Identifier: MIT
-- 每个原位在两半各重复 d 次，前半保持原值，后半取反。所有编码字都处在汉明立方体正中心层。
import LoopQGuard
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}

def dim (q d : Nat) := d*q+d*q

def expected (d : Nat) (x : Guard.Word q) (j : Nat) :=
  if j<d*q then Guard.get x (j%q) else !(Guard.get x (j%q))

def pack (d : Nat) (x : Guard.Word q) (i : Fin (dim q d)) := expected d x i.val
def read (y : Guard.Word (dim q d)) (i : Fin q) := Guard.get y i.val
def Matches (y : Guard.Word (dim q d)) :=
  ∀ j, j<dim q d → Guard.get y j=expected d (read y) j

theorem dim_lb (q : Nat) (hd : 1≤d) : q≤d*q := by
  have h := Nat.mul_le_mul_right q hd
  simpa using h

theorem modulus (d q j : Nat) : (d*q+j)%q=j%q := by
  rw [Nat.add_mod]
  simp [Nat.mod_mod]

theorem valid_mod {j : Nat} (lt : j<dim q d) : j%q<q := by
  have pos : 0<q := by
    by_cases z : q=0
    · simp [z,dim] at lt; omega
    omega
  exact Nat.mod_lt _ pos

theorem packed (x : Guard.Word q) (j : Nat) (h : j<dim q d) :
    Guard.get (pack d x) j=expected d x j := by
  rw [Guard.get,dif_pos h]
  rfl

theorem read_pack (hd : 1≤d) (x : Guard.Word q) : read (pack d x)=x := by
  funext i
  have a := dim_lb q hd
  have t : i.val<d*q := by omega
  rw [read,packed _ _ (by unfold dim; omega),expected,if_pos t,Nat.mod_eq_of_lt i.isLt,
      Guard.get,dif_pos i.isLt]

theorem pack_matches (hd : 1≤d) (x : Guard.Word q) : Matches (pack d x) := by
  intro j h
  rw [packed _ _ h,read_pack hd]

theorem matches_iff (hd : 1≤d) (y : Guard.Word (dim q d)) :
    Matches y ↔ y=pack d (read y) := by
  constructor
  · intro a
    funext i
    have m := a _ i.isLt
    rw [Guard.get,dif_pos i.isLt] at m
    exact m
  intro h
  exact h.symm ▸ pack_matches hd (read y)

theorem pack_inj (hd : 1≤d) {x y : Guard.Word q} (e : pack d x=pack d y) : x=y :=
  (read_pack hd x).symm.trans ((congrArg read e).trans (read_pack hd y))

theorem repeat_count (p : Nat → Bool) (q d : Nat) :
    count (fun j => p (j%q)) (d*q)=d*count p q := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    rw [Nat.succ_mul,count_cut,ih,Nat.succ_mul]
    congr 1
    apply count_congr
    intro j h
    rw [modulus,Nat.mod_eq_of_lt h]

theorem down (d : Nat) (x : Guard.Word q) (j : Nat) (h : j<d*q) :
    Guard.get (pack d x) j=Guard.get x (j%q) := by
  rw [packed _ _ (by unfold dim; omega),expected,if_pos h]
theorem up (d : Nat) (x : Guard.Word q) (j : Nat) (h : j<d*q) :
    Guard.get (pack d x) (d*q+j)= !(Guard.get x (j%q)) := by
  rw [packed _ _ (by unfold dim; omega),expected,if_neg (by omega),modulus]

theorem distances (d : Nat) (x y : Guard.Word q) :
    hamming (pack d x) (pack d y)=2*d*hamming x y := by
  let p := fun j => Guard.get x j != Guard.get y j
  let f := fun j => Guard.get (pack d x) j != Guard.get (pack d y) j
  have a : count f (d*q)=d*count p q := by
    rw [←repeat_count]
    apply count_congr
    intro j h
    simp only [f,p,down d _ _ h]
  have b : count (fun j => f (d*q+j)) (d*q)=d*count p q := by
    rw [←repeat_count]
    apply count_congr
    intro j h
    simp only [f,p,up d _ _ h]
    cases Guard.get x (j%q) <;> cases Guard.get y (j%q) <;> rfl
  change count f (d*q+d*q)=2*d*count p q
  rw [count_cut,a,b,Nat.mul_assoc]
  omega

theorem count_both {p t : Nat → Bool} {k : Nat}
    (h : ∀ j, j<k → t j= !(p j)) : count p k+count t k=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := ih (fun j m => h j (by omega))
    rw [count,count,h k (by omega)]
    cases p k <;> simp <;> omega

theorem central (d : Nat) (x : Guard.Word q) (b : Bool) :
    hamming (pack d x) (fun _ => b)=d*q := by
  unfold hamming dim
  rw [count_cut]
  apply count_both
  intro j h
  rw [down _ _ _ h,up _ _ _ h]
  have a : j<d*q+d*q := by omega
  have c : d*q+j<d*q+d*q := by omega
  have e : Guard.get (fun _ : Fin (d*q+d*q) => b) j=b := by simp [Guard.get,a]
  have f : Guard.get (fun _ : Fin (d*q+d*q) => b) (d*q+j)=b := by simp [Guard.get,c]
  rw [e,f]
  cases Guard.get x (j%q) <;> cases b <;> rfl

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.matches_iff
#print axioms LoopLock.Quant.Middle.distances
#print axioms LoopLock.Quant.Middle.central

