/-
SPDX-License-Identifier: MIT
末端总定理。一次给出标准盘、可采纳且一致的打折真距离、所有受上界约束的
整数尺度估价、两种搜索与给定最短解的长度验优，并核算显式盘面输入位数。
-/
import LoomWitness
open Belt Belt.Reversed ClearRows Parking OptimalSearch OptimalSearch.Sliding.Hard
namespace Loom.Route
set_option maxHeartbeats 1600000
variable {n z w : Nat}

-- 正整数 z 的标准二进制位数。盘面一格可用 0 到 n²−1，0 表示空格。
def bits (z : Nat) := z.log2 + 1
def boardBits (n : Nat) := bits (n*n-1)*(n*n)

theorem exact_bits (pos : 0<z) : z<2^(bits z) ∧ 2^(bits z-1)≤z := by
  have nz : z≠0 := by omega
  constructor
  · exact (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  · unfold bits
    rw [Nat.add_sub_cancel]
    apply Nat.le_of_not_lt
    intro h
    exact (Nat.lt_irrefl _) ((Nat.log2_lt nz).mpr h)

theorem word_width (pos : 0<z) : 2^(bits z)≤2*z := by
  have enough := (exact_bits pos).2
  rw [bits,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 enough

theorem board_count (big : 65536≤n) :
    2^(boardBits n) ≤ (count (n/8192))^(2^34) := by
  have large := Nat.le_mul_of_pos_right n (show 0<n by omega)
  have width := word_width (z:=n*n-1) (by omega)
  exact bit_count big (by omega)

theorem n_count (big : 65536≤n) :
    2^((bits n)*(n*n)) ≤ (count (n/8192))^(2^34) := by
  have pos : 0<n := by omega
  exact bit_count big (Nat.le_trans (word_width pos)
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ pos)))

def Records (n N scale : Nat) (S : Normal n) (H : Normal n → Nat) :=
  ∀ next, Enumerates (RealEdge n) next → ∀ prune,
    EveryRun (RealEdge n) next H scale S (rowGoal n) prune N ∧
      ∀ d, Exact (RealEdge n) S (rowGoal n) d →
        VerifyRuns next H scale S (rowGoal n) d prune N

-- 估价与后继顺序在起点、目标选定以后任取，允许不一致估价。
def Hard (n N : Nat) (S : Normal n) :=
  Filled n S ∧ Filled n (rowGoal n) ∧
  (∃ d, Exact (RealEdge n) S (rowGoal n) d) ∧
  ∀ (scale : Nat) (H : Normal n → Nat), 0<scale →
    (∀ x k, Walk (RealEdge n) x k (rowGoal n) → n*H x≤scale*((n-discount)*k)) →
    Records n N scale S H

noncomputable def strongest (n : Nat) :=
  Relative.top (RealEdge n) (rowGoal n) n discount

def Sharp (n N : Nat) (S : Normal n) :=
  let H := strongest n
  Admissible (RealEdge n) H n (rowGoal n) ∧ H (rowGoal n)=0 ∧
  (∀ x y, RealEdge n x y → H x≤H y+n) ∧
  (∀ x d, Exact (RealEdge n) x (rowGoal n) d → H x+discount*d=n*d) ∧
  Records n N n S H ∧
  ∀ prune, EveryRun (RealEdge n) (adjacent n) H n S (rowGoal n) prune N ∧
    ∀ d, Exact (RealEdge n) S (rowGoal n) d →
      VerifyRuns (adjacent n) H n S (rowGoal n) d prune N

theorem sharp_of_hard {N : Nat} {S : Normal n} (large : discount≤n) (hard : Hard n N S) :
    Sharp n N S := by
  have hn := Relative.pos_n (A:=1) (B:=factor) large (by decide)
  have answer := hard.2.2.2 n (strongest n) hn (Relative.top_cap _ _ _ _)
  refine ⟨Relative.top_admissible _ _ _ _,Relative.top_zero _ _ _ _,
    fun _ _ e => Relative.top_consistent (fun _ _ f => edge_rev f) _ _ _ e,
    ?_,answer,answer _ (standard_edges n)⟩
  intro x d best
  unfold strongest
  rw [Relative.top_value best,←Nat.add_mul,Nat.sub_add_cancel large]

theorem hard_from_witness {N : Nat} {S : Puzzle n} (large : discount≤n) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n (n/8192) 1 factor S out) : Hard n N (rotate n S) := by
  have ok := paths.filled large (by decide) many
  have run := standard_top large (by decide) many out inj paths _ (standard_edges n) true
  refine ⟨ok.1,ok.2.1,run.2.1,?_⟩
  intro scale H pos cap next enum prune
  have both := standard large (by decide) many out inj paths pos cap next enum prune
  exact ⟨both.1,both.2.2⟩

-- 供给是唯一的单带几何接口。常数 K=2·16384³=2^43，要求 n≥K。
theorem complete (large : discount≤n) (mult : 8 ∣ n)
    (s : Supply (tileset n (n/8192)) (n/8192)) :
    let r := n/8192
    let N := r^(r*r)
    0<N ∧ 2^(boardBits n)≤N^(2^34) ∧ 2^((bits n)*(n*n))≤N^(2^34) ∧
    (∀ w, 2^w≤2*(n*n) → 2^(w*(n*n))≤N^(2^34)) ∧
    ∃ S : Normal n, S.2=((n:Int)-2,(n:Int)) ∧ Hard n N S ∧ Sharp n N S := by
  have big := Nat.le_trans (show 65536≤discount by decide) large
  obtain ⟨S,blank,out,inj,paths⟩ := family big mult s
  have hard := hard_from_witness large (count_pos _) out inj paths
  have goal : (rotate n S).2=((n:Int)-2,(n:Int)) := by
    change mirror n S.2=_
    rw [blank]
    apply Prod.ext <;> simp only [mirror] <;> omega
  dsimp only
  rw [← count_formula]
  exact ⟨count_pos _,board_count big,n_count big,fun _ h => bit_count big h,
    rotate n S,goal,hard,sharp_of_hard large hard⟩

theorem value_discount : discount=2^43 := by decide

#print axioms exact_bits
#print axioms hard_from_witness
#print axioms complete
#print axioms value_discount
end Loom.Route
