-- 显式多项式规模上界。变量编号按输入位置，不依赖原变量名的数值大小。
import LoopSAT
namespace LoopLock.SAT
open LoopLock

-- 非负整数的上界为子句个数 l 的二次多项式。
def maxVertices (l : Nat) : Nat := 3*((3*l+1)*(3*(l+1)+4)+l+2)
def maxSide (l : Nat) : Nat := 15*maxVertices l+1

-- 盘用二进制坐标，候选词写行列、正负和索引。头中 n 用一元，阈值和词长使用 width n 位。
def maxOutput (l : Nat) : Nat :=
  let n := maxSide l
  n+1+2*(n+1)+n*n*(2*(n+1))+n*(2+(n+1))

theorem m_bound {cs : Raw} (h : Three cs) : mSize cs≤maxVertices cs.length := by
  have v := name_bound h
  have a := Nat.mul_le_mul_right (3*(cs.length+1)+4) (Nat.add_le_add_right v 1)
  unfold mSize countG countD maxVertices
  simp only [parse]
  omega

theorem k_bound (cs : Raw) :
    0≤cutoff cs ∧ cutoff cs+2<sideN cs := by
  have m : 2≤mSize cs := by
    have b := pieces_le (links (parse cs)) (vertices (parse cs))
    rw [fallback_two,vertex_count] at b
    exact b
  rw [cutoff,n_exact]; omega

theorem n_bound {cs : Raw} (h : Three cs) :
    0<sideN cs ∧ (sideN cs).toNat ≤ maxSide cs.length := by
  have m := m_bound h
  have pos : 0<sideN cs := by have z := k_bound cs; omega
  have e := Int.toNat_of_nonneg (show 0≤sideN cs by omega)
  have t := n_exact cs
  unfold maxSide
  omega

theorem width_bound {cs : Raw} (h : Three cs) :
    width (sideN cs) ≤ maxSide cs.length+1 := by
  have a := (n_bound h).2
  have b := Nat.log2_le_self (sideN cs).toNat
  unfold width; omega

theorem word_bound {cs : Raw} (h : Three cs) :
    (candidate cs).length < (sideN cs).toNat := by
  have e := (candidate_legal h).2.2
  have z := k_bound cs
  have a := Int.toNat_of_nonneg (show 0≤sideN cs by omega)
  omega

theorem output_bound {cs : Raw} (h : Three cs) :
    (sideN cs).toNat+1+2*width (sideN cs)+(boardData cs).length+(wordData cs).length
      ≤ maxOutput cs.length := by
  have u := (n_bound h).2
  have v := width_bound h
  have z := word_bound h
  have r := Nat.mul_le_mul (Nat.mul_le_mul u u) (Nat.mul_le_mul_left 2 v)
  have t := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt z) u) (Nat.add_le_add_left v 2)
  rw [boardData,wordData,writeBoard_size,writeWord_size]
  dsimp only [maxOutput]
  omega

#print axioms n_bound
#print axioms output_bound
end LoopLock.SAT
