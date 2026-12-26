-- 与矩阵版共用读取器，线性边长输出采用相同位流格式。
import LoopLinear
import LoopPacked
namespace LoopLock.Sparse
open LoopLock.SAT (Raw RawSat Three unary unary_size readUnary_spec take_prefix drop_prefix unpack)

def maxOutput (l : Nat) : Nat :=
  let n := 1296*l+541
  n+1+2*(n+1)+n*n*(2*(n+1))+n*(2+(n+1))

theorem output_bound {cs : Raw} (h : Three cs) :
    (sideN cs).toNat+1+2*width (sideN cs)+(boardData cs).length+(wordData cs).length
      ≤ maxOutput cs.length := by
  have u := (n_bound h).2
  have v : width (sideN cs) ≤ 1296*cs.length+541+1 :=
    Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) u)
  have z := word_bound h
  have r := Nat.mul_le_mul (Nat.mul_le_mul u u) (Nat.mul_le_mul_left 2 v)
  have t := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt z) u) (Nat.add_le_add_left v 2)
  rw [boardData,wordData,writeBoard_size,writeWord_size]
  dsimp only [maxOutput]
  omega

def pack (cs : Raw) : Bits :=
  let n := sideN cs
  unary n.toNat ++ (digits (cutoff cs).toNat (width n) ++
    (digits (candidate cs).length (width n) ++ (wordData cs ++ boardData cs)))

theorem pack_size {cs : Raw} (h : Three cs) : (pack cs).length ≤ maxOutput cs.length := by
  have e := output_bound h
  simp only [pack,List.length_append,unary_size,digits_size]
  omega

theorem unpack_pack {cs : Raw} (h : Three cs) :
    unpack (pack cs)=
      ⟨sideN cs,cutoff cs,candidate cs,readBoard (sideN cs) (boardData cs)⟩ := by
  have z := k_bound cs
  have n := Int.toNat_of_nonneg (show 0≤sideN cs by omega)
  have k := Int.toNat_of_nonneg z.1
  have kd := digit_bound (n:=sideN cs) (i:=cutoff cs) ⟨z.1,by omega⟩
  have ld : (candidate cs).length < 2^width (sideN cs) :=
    Nat.lt_trans (word_bound h) Nat.lt_log2_self
  have l : (candidate cs).length*(2+width (sideN cs))=(wordData cs).length :=
    (writeWord_size _ _).symm
  simp only [unpack,pack,readUnary_spec,n,readDigits_spec kd,readDigits_spec ld,k,l,
    take_prefix,drop_prefix]
  rw [wordData,readWord_spec (candidate_legal h).1]

theorem packed_threshold {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    AtMost z.n z.position z.threshold ↔ RawSat cs := by
  rw [unpack_pack h]
  exact bits_threshold_iff h

theorem packed_optimal {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    Optimal z.n z.position z.word ↔ ¬RawSat cs := by
  rw [unpack_pack h]
  dsimp only
  rw [boardData,read_optimal (board_ok h)]
  exact optimal_iff h

theorem packed_promise {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    Legal z.n z.word ∧ Solves z.n z.position z.word ∧
    (z.word.length : Int)=z.threshold+2 ∧
    (AtMost z.n z.position z.threshold ∨ Optimal z.n z.position z.word) := by
  rw [unpack_pack h]
  dsimp only
  have e := candidate_legal h
  rw [boardData,read_solve (board_ok h),read_atMost (board_ok h),
    read_optimal (board_ok h),threshold_iff h,optimal_iff h]
  exact ⟨e.1,e.2.1,e.2.2,Classical.em _⟩

#print axioms pack_size
#print axioms unpack_pack
#print axioms packed_threshold
#print axioms packed_optimal
#print axioms packed_promise
end LoopLock.Sparse
