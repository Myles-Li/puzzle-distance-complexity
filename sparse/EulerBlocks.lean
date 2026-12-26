-- 所有有序小段可以一次遍历。顶点编码高位取小段号，逆欧拉重启顺序自动保留每一小段的位置。
import sparse.EulerPath
namespace MultiMatch
open SharedLine Freight
variable {M K i j z t : Nat} {a : Perm M} {b s d : Nat → Nat}

def Ordered (M : Nat) (b : Nat → Nat) := ∀ i j, i≤j → j<M → b i≤b j

theorem cuts_unique {f g : Nat → Nat} (u : Ordered M f) (v : Ordered M g)
    (equal : ∀ x, total M (fun i => if f i≤x then 1 else 0)=
      total M (fun i => if g i≤x then 1 else 0)) (hi : i<M) :
    g i≤f i := by
  by_cases e : g i≤f i
  · exact e
  have p : total M (fun j => (if g j≤f i then 1 else 0)+(if j=i then 1 else 0)) ≤
      total M (fun j => if f j≤f i then 1 else 0) := by
    apply total_mono
    intro j hj
    by_cases ji : j<i
    · rw [if_neg (Nat.ne_of_lt ji),if_pos (u j i (Nat.le_of_lt ji) hi)]
      split <;>omega
    have q := v i j (by omega) hj
    rw [if_neg (show ¬g j≤f i by omega)]
    by_cases x : j=i
    · subst j;simp
    rw [if_neg x];omega
  rw [total_add,one_cell,if_pos hi,equal] at p
  omega

theorem Perm.sorted (a : Perm M) (base : Ordered M b)
    (ord : Ordered M (fun j => b (a j))) (hi : i<M) : b (a i)=b i := by
  have eq (x : Nat) : total M (fun j => if b (a j)≤x then 1 else 0)=
      total M (fun j => if b j≤x then 1 else 0) :=
    a.total_eq (fun j => if b j≤x then 1 else 0)
  exact Nat.le_antisymm (cuts_unique base ord (fun x => (eq x).symm) hi)
    (cuts_unique ord base eq hi)

namespace Euler
structure Clustered (M K : Nat) (s d b : Nat → Nat) : Prop where
  order : Ordered M b
  respected : ∀ x y, x<M → y<M → s x≤d y → b x≤b y
  top : ∀ i, i<M → d i≤K

theorem hit_blocks (bal : Closed M s d) (groups : Clustered M K s d b) :
    ∃ a : Perm M, (∀ i, i<M → b (a i)=b i) ∧
      (∀ i, i<M → before s a i≤d (a i)) ∧ total M (distance s d a) ≤ K := by
  obtain ⟨a,up,price⟩ := ordered bal groups.top
  have monotone : Ordered M (fun i => b (a i)) := by
    intro i j ij jm
    induction j with
    | zero => rw [show i=0 by omega];omega
    | succ j ih =>
      by_cases hit : i=j+1
      · subst i;omega
      have q := up _ jm
      simp only [before,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at q
      exact Nat.le_trans (ih (by omega) (by omega))
        (groups.respected _ _ (a.valid j (by omega)) (a.valid _ jm) q)
  exact ⟨a,fun _ h => a.sorted groups.order monotone h,up,price⟩

theorem priced (bal : Closed M s d) (groups : Clustered M K s d b)
    (jumps : Nat → Nat → Nat) (first : Nat) (pitch : Nat)
    (bound : ∀ x y, x<M → y<M → s x≤d y → jumps x y ≤ pitch*(d y-s x)) :
    ∃ a : Perm M, (∀ i, i<M → b (a i)=b i) ∧ total M (fun i =>
      if i=0 then first else jumps (a (i-1)) (a i)) ≤ first + pitch*K := by
  obtain ⟨a,keep,up,fee⟩ := hit_blocks bal groups
  refine ⟨a,keep,?_⟩
  have h : total M (fun i => if i=0 then first else jumps (a (i-1)) (a i)) ≤
      total M (fun i => first*(if i=0 then 1 else 0)+pitch*distance s d a i) := by
    apply total_mono
    intro i hi
    by_cases zero : i=0
    · simp [zero];exact Nat.le_add_right _ _
    have u := up i hi
    rw [before,if_neg zero] at u
    simp only [if_neg zero,Nat.mul_zero,Nat.zero_add,distance,before]
    exact bound _ _ (a.valid _ (by omega)) (a.valid _ hi) u
  rw [total_add,total_mul,total_mul,one_cell] at h
  apply Nat.le_trans h
  exact Nat.add_le_add (by split <;> simp) (Nat.mul_le_mul_left _ fee)

#print axioms priced
end Euler
end MultiMatch
