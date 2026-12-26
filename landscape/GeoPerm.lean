/-
SPDX-License-Identifier: MIT
把 0,…,q!−1 分别写成双向置换。首项与零交换，其余位置递归。
各模块以 q! 为进制取一位，一共 (q!)^q 组相异选择。
-/
import GeoInner
namespace Geo
set_option maxHeartbeats 1000000
variable {q p k h : Nat}

def same (q : Nat) : Perm q := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def fixZero (f : Fin q → Fin q) : Fin (q+1) → Fin (q+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def flipZero (j i : Fin (q+1)) := if i=0 then j else if i=j then 0 else i

theorem flip_involutive (j i : Fin (q+1)) : flipZero j (flipZero j i)=i := by
  by_cases zero : i=0
  · subst i
    by_cases same : j=0 <;> simp [flipZero,same]
  by_cases same : i=j
  · subst j; simp [flipZero,zero]
  · simp [flipZero,zero,same]

theorem fix_inverse {f g : Fin q → Fin q} (law : ∀ i, f (g i)=i) (j : Fin (q+1)) :
    fixZero f (fixZero g j)=j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact congrArg Fin.succ (law j)

def insert (j : Fin (q+1)) (p : Perm q) : Perm (q+1) where
  to := fun i => flipZero j (fixZero p.to i)
  back := fun i => fixZero p.back (flipZero j i)
  left := by
    intro i
    dsimp only
    rw [flip_involutive]
    exact fix_inverse p.left _
  right := by
    intro i
    dsimp only
    rw [fix_inverse p.right,flip_involutive]

theorem insert_zero (j : Fin (q+1)) (p : Perm q) : (insert j p).to 0 = j := by
  change flipZero j 0=j
  simp [flipZero]

theorem insert_cancel {j : Fin (q+1)} {a b : Perm q}
    (eq : ∀ i, (insert j a).to i=(insert j b).to i) : ∀ i, a.to i=b.to i := by
  intro i
  have e := congrArg (flipZero j) (eq i.succ)
  change flipZero j (flipZero j (a.to i).succ)=flipZero j (flipZero j (b.to i).succ) at e
  rw [flip_involutive,flip_involutive] at e
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val e))


def perm : (q : Nat) → Nat → Perm q
  | 0,_ => same 0
  | q+1,k => insert ⟨k%(q+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ (perm q (k/(q+1)))

theorem perm_inj (lo : k<Belt.fact q) (hi : h<Belt.fact q)
    (eq : ∀ i, (perm q k).to i=(perm q h).to i) : k=h := by
  induction q generalizing k h with
  | zero => simp only [Belt.fact] at lo hi; omega
  | succ q ih =>
    simp only [perm] at eq
    have head := eq 0
    rw [insert_zero,insert_zero] at head
    have first : k%(q+1)=h%(q+1) := congrArg Fin.val head
    rw [head] at eq
    rw [Belt.fact] at lo hi
    exact Belt.recover first (ih (Belt.pieces (by omega) lo) (Belt.pieces (by omega) hi)
      (insert_cancel eq))

def layers (q k : Nat) : Nat → Perm q
  | 0 => perm q (k%Belt.fact q)
  | j+1 => layers q (k/Belt.fact q) j

theorem layers_inj (lo : k<Belt.fact q^p) (hi : h<Belt.fact q^p)
    (eq : ∀ j, j<p → ∀ i, ((layers q k j).to i)=((layers q h j).to i)) : k=h := by
  induction p generalizing k h with
  | zero => simp only [Nat.pow_zero] at lo hi; omega
  | succ p ih =>
    have pos := Belt.fact_pos q
    have z := perm_inj (q:=q) (k:=k%Belt.fact q) (h:=h%Belt.fact q)
      (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (eq 0 (by omega))
    rw [Nat.pow_succ,Nat.mul_comm] at lo hi
    exact Belt.recover z (ih (Belt.pieces pos lo) (Belt.pieces pos hi)
      (fun j hj => eq (j+1) (by omega)))

def multiplicity (q : Nat) := Belt.fact q ^ q
theorem positive (q : Nat) : 0<multiplicity q := Nat.pow_pos (Belt.fact_pos q)
#print axioms layers_inj
end Geo
