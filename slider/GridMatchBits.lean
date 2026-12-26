-- SPDX-License-Identifier: MIT
import GridBallot

/-!
用二元公式检查给定串与整段重复码至多相差一处。
比较的位数为 d，公式至多二次。包含 d=0 的情形。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m q n : Nat} {I : Type}

def source (m q : Nat) (i : Fin (width m q)) : Fin m :=
  (uncomponent (2*(q+1)+1) m i).1

theorem center_eq (x : Bits m) (i : Fin (width m q)) : center q x i = x (source m q i) := by
  let k := 2*(q+1)+1
  let f := fun j => x (source m q j)
  have h : unflatten k m f = copy x (q+1) := by
    funext a b
    rw [component_read]
    simp only [f,source,k,component_inv,copy]
  have u := congrArg (flatten k m) h
  rw [flat_unflat] at u
  exact congrFun u.symm i

theorem unique_iff (v : Bits n) :
    SwitchCost.count v ≤ 1 ↔ ∀ i j, v i=true → v j=true → i=j := by
  refine ⟨?_,unique_count _⟩
  intro bound i j a b
  apply Classical.byContradiction
  intro ne
  let p := fun k => if k=i then 1 else 0
  let r := fun k => if k=j then 1 else 0
  have lo : ∀ k, p k + r k ≤ (v k).toNat := by
    intro k
    by_cases h : k=i
    · subst k;simp [p,r,a,ne]
    by_cases t : k=j
    · subst k;simp [p,r,b,h]
    simp [p,r,h,t]
  have tot := mono lo
  rw [total_add] at tot
  have l : 1 ≤ total n p := by simpa only [p,if_true] using below p i
  have r' : 1 ≤ total n r := by simpa only [r,if_true] using below r j
  have bad := Nat.le_trans (Nat.add_le_add l r') (Nat.le_trans tot bound)
  omega

def identical (f g : Fin n → I) :=
  each (fun i => equal (atom (f i)) (atom (g i)))

def close (f g : Fin n → I) :=
  each (fun i => each (fun j =>
    either (equal (atom (f i)) (atom (g i)))
      (either (equal (atom (f j)) (atom (g j))) (lit (decide (i=j))))))

theorem identical_eval (e : I → Bool) (f g : Fin n → I) :
    eval e (identical f g) = true ↔ (fun i => e (f i))=(fun i => e (g i)) := by
  simp only [identical,each_eval,eval_equal,eval_atom,beq_iff_eq]
  exact ⟨fun t => funext t, fun t => congrFun t⟩

theorem close_eval (e : I → Bool) (f g : Fin n → I) :
    eval e (close f g) = true ↔ distance (fun i => e (f i)) (fun i => e (g i)) ≤ 1 := by
  simp only [close,each_eval,eval_equal,eval_atom,eval_either,eval_lit,beq_iff_eq,
    Bool.or_eq_true,decide_eq_true_eq,distance,unique_iff,miss,bne_iff_ne]
  constructor
  · intro test i j a b
    exact ((test i j).resolve_left a).resolve_left b
  intro no i j
  by_cases a : e (f i)=e (g i)
  · exact .inl a
  by_cases b : e (f j)=e (g j)
  · exact .inr (.inl b)
  exact .inr (.inr (no i j a b))

theorem close_size (f g : Fin n → I) : (close f g).size ≤ n*(n*10+2)+1 := by
  apply each_size (k:=n*10+1)
  intro i
  apply each_size (k:=9)
  intro j
  exact Nat.le_refl _

#print axioms center_eq
#print axioms unique_iff
#print axioms identical_eval
#print axioms close_eval
#print axioms close_size
end Grid.Census
