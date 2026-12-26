-- SPDX-License-Identifier: MIT
-- 逐位 Hamming 距离。嵌入原立方体后，两黑白端点的距离各增加恰好 r。
import LoopQGDef
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count p k+(if p k then 1 else 0)

def get (x : Word q) (j : Nat) := if h : j<q then x ⟨j,h⟩ else false

def hamming (x y : Word q) := count (fun j => get x j != get y j) q

theorem count_congr {p t : Nat → Bool} {k : Nat} (h : ∀ j, j<k → p j=t j) :
    count p k=count t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count,count,ih (fun j m => h j (by omega)),h k (by omega)]

theorem count_cut (p : Nat → Bool) (m k : Nat) :
    count p (m+k)=count p m+count (fun j => p (m+j)) k := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.add_succ,count,count,ih]
    omega

theorem count_const (b : Bool) (k : Nat) :
    count (fun _ => b) k=if b then k else 0 := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [count,ih]; cases b <;> simp

theorem below (x : Word q) (j : Nat) (h : j<q) :
    get (plug r x) j=get x j := by
  have lt : j<width q r := by unfold width; omega
  rw [get,dif_pos lt,plug,dif_pos h,get,dif_pos h]

theorem above (x : Word q) (j : Nat) (h : j<2*r) :
    get (plug r x) (q+j)=mark r j := by
  have lt : q+j<width q r := by unfold width; omega
  rw [get,dif_pos lt,plug,dif_neg (show ¬q+j<q by omega)]
  simp [show q+j-q=j by omega]

theorem dist_formula (x : Word q) (y : Word (width q r)) :
    hamming (plug r x) y=hamming x (read y)+
      count (fun j => mark r j != token y j) (2*r) := by
  unfold hamming width
  rw [count_cut]
  congr 1
  · apply count_congr
    intro j h
    have w : j<width q r := by unfold width; omega

    rw [below _ _ h]
    unfold width at w
    simp [get,w,h,read,low]
  apply count_congr
  intro j h
  have w : q+j<width q r := by unfold width; omega

  rw [above _ _ h]
  unfold width at w
  simp [get,w,h,token,high]

theorem isometry (x z : Word q) (r : Nat) :
    hamming (plug r x) (plug r z)=hamming x z := by
  have e : count (fun j => mark r j != token (plug r z) j) (2*r)=
      count (fun _ => false) (2*r) := by
    apply count_congr
    intro j h
    simp [plug_active r z j h]
  rw [dist_formula,read_plug,e,count_const]
  rfl

theorem monochrome (x : Word q) (r : Nat) (b : Bool) :
    hamming (plug r x) (fun _ => b)=hamming x (fun _ => b)+r := by
  let y : Word (width q r) := fun _ => b
  let p := fun j => mark r j != token y j
  have a : count p r=count (fun _ => b) r := by
    apply count_congr
    intro j h
    have t : j<2*r := by omega
    simp [p,token,t,mark,show ¬r≤j by omega,y]
  have c : count (fun j => p (r+j)) r=count (fun _ => !b) r := by
    apply count_congr
    intro j h
    have t : r+j<2*r := by omega
    simp [p,token,t,mark,show r≤r+j by omega,y]
  have e : count p (2*r)=r := by
    rw [show 2*r=r+r by omega,count_cut,a,c,count_const,count_const]
    cases b <;> simp
  change hamming _ y=_
  rw [dist_formula,e]
  rfl

theorem ball_inactive (y : Word (width q r)) (b : Bool)
    (near : hamming y (fun _ => b)<r) : ¬Active y := by
  intro a
  have z := monochrome (read y) r b
  rw [←(active_plug y).mp a] at z
  omega

theorem hamming_self (x : Word q) : hamming x x=0 := by
  simp [hamming,count_const]

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.isometry
#print axioms LoopLock.Quant.Guard.monochrome
#print axioms LoopLock.Quant.Guard.ball_inactive

