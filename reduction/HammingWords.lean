-- SPDX-License-Identifier: MIT
import HammingCore

/-! 全部输入使用 Fin n → Bool。拼接、拆分、一元费用以及多数码展平是实际函数。 -/
namespace PuzzleLogic
open SwitchCost
variable {n m k : Nat}

def zeros (n : Nat) : Bits n := fun _ => false
def ones (n : Nat) : Bits n := fun _ => true
def bit (b : Bool) : Bits 1 := fun _ => b

def leftIdx (m : Nat) (i : Fin n) : Fin (n+m) := ⟨i.val,by omega⟩
def rightIdx (n : Nat) (j : Fin m) : Fin (n+m) := ⟨n+j.val,by omega⟩

def headPart (n m : Nat) (z : Bits (n+m)) : Bits n := fun i => z (leftIdx m i)
def tailPart (n m : Nat) (z : Bits (n+m)) : Bits m := fun j => z (rightIdx n j)

def cat (x : Bits n) (y : Bits m) : Bits (n+m) := fun i =>
  if h : i.val < n then x ⟨i.val,h⟩ else y ⟨i.val-n,by omega⟩

@[simp] theorem catL (x : Bits n) (y : Bits m) (i : Fin n) :
    cat x y (leftIdx m i) = x i := by
  simp [cat,leftIdx,i.isLt]

@[simp] theorem catR (x : Bits n) (y : Bits m) (i : Fin m) :
    cat x y (rightIdx n i) = y i := by
  simp [cat,rightIdx,show ¬ n+i.val<n by omega]
  exact congrArg y (Fin.ext (by simp; omega))

@[simp] theorem cat_head (x : Bits n) (y : Bits m) : headPart n m (cat x y) = x :=
  funext (catL x y)

@[simp] theorem cat_tail (x : Bits n) (y : Bits m) : tailPart n m (cat x y) = y :=
  funext (catR x y)

theorem parts (n m : Nat) (i : Fin (n+m)) :
    (∃ j : Fin n, leftIdx m j = i) ∨ (∃ j : Fin m, rightIdx n j = i) := by
  by_cases h : i.val<n
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  exact Or.inr ⟨⟨i.val-n,by omega⟩,Fin.ext (by simp [rightIdx]; omega)⟩

@[simp] theorem cat_both (n m : Nat) (z : Bits (n+m)) :
    cat (headPart n m z) (tailPart n m z)=z := by
  funext i
  rcases parts n m i with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;> simp [headPart,tailPart]

theorem total_split (n m : Nat) {k : Nat} (f : Fin k → Nat) (e : k=n+m) :
    total k f = total n (fun i => f ⟨i.val,by omega⟩) +
      total m (fun j => f ⟨n+j.val,by omega⟩) := by
  induction n generalizing k with
  | zero =>
    have h : k=m := by omega
    cases h
    simp only [total,Nat.zero_add]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [total,total]
      rw [ih (fun i => f i.succ) (by omega)]
      rw [← Nat.add_assoc (f 0)]
      apply congrArg (Nat.add _)
      apply congrArg (total m)
      funext i
      apply congrArg f
      apply Fin.ext
      simp
      omega

theorem distance_cat (x z : Bits n) (y w : Bits m) :
    distance (cat x y) (cat z w)=distance x z+distance y w := by
  unfold distance count
  rw [total_split n m _ rfl]
  change total n (fun i => (miss (cat x y) (cat z w) (leftIdx m i)).toNat) +
    total m (fun j => (miss (cat x y) (cat z w) (rightIdx n j)).toNat) = _
  simp [miss]

def unary (m k : Nat) : Bits m := fun i => decide (i.val < k)

theorem unary_count (h : k ≤ m) : count (unary m k) = k := by
  induction m generalizing k with
  | zero => have hk : k=0 := by omega
            subst k
            rfl
  | succ m ih =>
    cases k with
    | zero =>
      have eq : unary (m+1) 0 = zeros (m+1) := by
        funext i
        simp [unary,zeros,Nat.not_lt_zero]
      rw [eq]; exact total_zero _
    | succ k =>
      have t := ih (k:=k) (by omega)
      unfold count at *
      rw [total]
      have eq : (fun i : Fin m => unary (m+1) (k+1) i.succ) = unary m k := by
        funext i
        unfold unary
        simp [Nat.succ_lt_succ_iff]
      have fst : (unary (m+1) (k+1) 0).toNat=1 := by simp [unary]
      rw [fst]
      have eq' : (fun i : Fin m => (unary (m+1) (k+1) i.succ).toNat) =
          (fun i => (unary m k i).toNat) := by
        funext i
        exact congrArg Bool.toNat (congrFun eq i)
      rw [eq',t]; omega

theorem ham_unary (h : k≤m) : distance (zeros m) (unary m k) = k := by
  have e : miss (zeros m) (unary m k) = unary m k := by
    funext i
    simp [miss,zeros]
  rw [distance,e,unary_count h]

theorem bit_ext (v : Bits 1) : v=bit (v 0) := by
  funext i
  have eq : i=0 := Fin.ext (by omega)
  rw [eq]
  rfl

theorem bit_cost (b : Bool) :
    distance (bit false) (bit b) = b.toNat := by
  cases b <;> rfl

/-- 展平时把第零个块放在最后，配合自然数乘法对第二参数的递归。 -/
def flatten (k : Nat) : (n : Nat) → (Fin n → Bits k) → Bits (k*n)
  | 0, _ => zeros 0
  | n+1,z => cat (flatten k n (fun i => z i.succ)) (z 0)

def unflatten (k : Nat) : (n : Nat) → Bits (k*n) → (Fin n → Bits k)
  | 0, _ => fun i => Fin.elim0 i
  | n+1,z => Fin.cases (tailPart (k*n) k z)
      (fun i => unflatten k n (headPart (k*n) k z) i)

@[simp] theorem flat_unflat (k n : Nat) (z : Bits (k*n)) :
    flatten k n (unflatten k n z)=z := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [flatten,unflatten]
    simp only [Fin.cases_zero,Fin.cases_succ,ih]
    exact cat_both _ _ _

@[simp] theorem unflat_flat (k n : Nat) (z : Fin n → Bits k) :
    unflatten k n (flatten k n z)=z := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [flatten,unflatten]
    simp only [cat_head,cat_tail,ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem distance_flat (k n : Nat) (x y : Fin n → Bits k) :
    distance (flatten k n x) (flatten k n y) =
      total n (fun i => distance (x i) (y i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flatten,flatten,distance_cat,ih,total]
    exact Nat.add_comm _ _

abbrev Repeated (n m : Nat) := Bits ((2*m+1)*n)
def repeatCode (x : Bits n) (m : Nat) : Repeated n m := flatten _ n (copy x m)
def majorityRead (n m : Nat) (w : Repeated n m) : Bits n :=
  SwitchCost.decode (unflatten _ n w)

theorem majority_near (x : Bits n) (m : Nat) (w : Repeated n m)
    (near : distance (repeatCode x m) w ≤ m) :
    majorityRead n m w=x := by
  apply Eq.symm
  unfold majorityRead
  apply decode_near
  unfold wideDist
  rw [←distance_flat,flat_unflat]
  exact near

@[simp] theorem majority_repeat (x : Bits n) (m : Nat) :
    majorityRead n m (repeatCode x m) = x :=
  majority_near x m _ (by rw [ham_refl]; omega)

#print axioms distance_cat
#print axioms ham_unary
#print axioms flat_unflat
#print axioms unflat_flat
#print axioms distance_flat
#print axioms majority_near
end PuzzleLogic
