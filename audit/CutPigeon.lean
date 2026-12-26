-- SPDX-License-Identifier: MIT
-- 两个分段端点的编号相同表示该区间完全落在一段。否则为跨段区间。
import CutQuery
set_option maxHeartbeats 1200000
namespace LiteralLength
variable {f : Nat → Nat} {n m i j b : Nat}

theorem preimages (inj : Injective n f) (j : Nat) :
    sum n (fun i => if f i=j then 1 else 0)≤1 := by
  by_cases h : ∃ i, i<n ∧ f i=j
  · obtain ⟨i,hi,e⟩ := h
    have same : sum n (fun z => if f z=j then 1 else 0)=
        sum n (fun z => if i=z then 1 else 0) := by
      apply sum_congr
      intro z hz
      have p : f z=j ↔ i=z := ⟨fun eq => inj i z hi hz (e.trans eq.symm),fun eq => eq ▸ e⟩
      simp only [p]
    rw [same,lone,if_pos hi];decide
  have off : sum n (fun i => if f i=j then 1 else 0)=sum n (fun _ => 0) :=
    sum_congr (fun i hi => if_neg (fun e => h ⟨_,hi,e⟩))
  rw [off,zeros]
  decide

theorem pigeon (inj : Injective n f) (inside : ∀ i, i<n → f i<m) : n≤m := by
  have k := sum_le (n:=m) (g:=fun _ => 1) (fun j _ => preimages inj j)
  rw [sum_comm,const,Nat.mul_one] at k
  have one := sum_congr (n:=n) (f:=fun i => sum m (fun j => if f i=j then 1 else 0))
    (g:=fun _ => 1) (fun i hi => by dsimp only;rw [lone,if_pos (inside i hi)])
  rw [const,Nat.mul_one] at one
  rwa [one] at k

def label (i j : Nat) := 2*i+if i=j then 0 else 1

theorem label_valid (ij : i≤j) (bound : j<b) : label i j<2*b-1 := by
  unfold label;split <;>omega

theorem label_match {k l : Nat} (ij : i≤j) (jk : j≤k) (kl : k≤l)
    (eq : label i j=label k l) : i=l := by
  unfold label at eq
  split at eq <;>split at eq <;>omega

end LiteralLength
#print axioms LiteralLength.pigeon
