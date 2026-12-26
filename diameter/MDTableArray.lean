-- SPDX-License-Identifier: MIT
-- 一维数组，地址为横纵块号的行主序号。槽内保存已安装的交叉器，空槽对应普通块。
import MDBudget
namespace MDGrid.Tables
open MDBudget
variable {A : Type}

theorem all_same (n : Nat) (a : A) (x : A) (h : x∈List.replicate n a) : x=a := by
  induction n with
  | zero => contradiction
  | succ n ih => exact (List.mem_cons.mp h).elim id ih

theorem blank_read (n i : Nat) (a : A) :
    (Array.mkArray n a).getD i a=a := by
  unfold Array.getD
  split
  · exact all_same n a _ (List.get_mem _ _ _)
  rfl

theorem write_len (xs : Array A) (i : Nat) (v : A) : (xs.setD i v).size=xs.size := by
  unfold Array.setD
  split
  · exact Array.size_set _ _ _
  rfl

theorem write_read (xs : Array A) (i j : Nat) (v d : A) (hi : i<xs.size) :
    (xs.setD i v).getD j d = if i=j then v else xs.getD j d := by
  rw [Array.setD,dif_pos hi]
  by_cases hj : j<xs.size
  · have e : j<(xs.set ⟨i,hi⟩ v).size := by rw [Array.size_set]; exact hj
    rw [Array.getD,dif_pos e,Array.getD,dif_pos hj]
    exact Array.getElem_set xs ⟨i,hi⟩ v j e
  have ne : i≠j := by omega
  have e : ¬j<(xs.set ⟨i,hi⟩ v).size := by rw [Array.size_set]; exact hj
  rw [Array.getD,dif_neg e,if_neg ne,Array.getD,dif_neg hj]

def key (w : Nat) (p : Nat×Nat) := p.2*w+p.1
def inside (w : Nat) (p : Nat×Nat) := p.1<w ∧ p.2<w

theorem key_lt {w : Nat} {p : Nat×Nat} (h : inside w p) : key w p < w*w := by
  have u := Nat.mul_le_mul_right w h.2
  rw [Nat.succ_mul] at u
  have l := h.1
  unfold key; omega

theorem key_eq {w : Nat} {p q : Nat×Nat} (a : inside w p) (b : inside w q)
    (eq : key w p=key w q) : p=q := by
  unfold key at eq
  have t : p.2=q.2 := by
    by_cases g : p.2<q.2
    · have u := Nat.mul_le_mul_right w g
      rw [Nat.succ_mul] at u
      have h := a.1
      omega
    by_cases h : q.2<p.2
    · have u := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at u
      have v := b.1
      omega
    omega
  rw [t] at eq
  exact Prod.ext (by omega) t

end MDGrid.Tables
