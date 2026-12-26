-- 与矩阵版共用读取器，线性边长输出采用相同位流格式。
import LoopStrong
import LoopLinearPacked
namespace LoopLock.Sharp
open LoopLock.SAT (Raw RawSat Three unary unary_size readUnary_spec take_prefix drop_prefix unpack)

def boardData (cs : Raw) := writeBoard (strongN cs) (strongP cs)
def wordData (cs : Raw) := writeWord (strongN cs) (strongWord cs)

theorem board_ok {cs : Raw} (h : Three cs) : BoardPerm (strongN cs) (strongP cs) :=
  graph_perm (reserve h) (Int.le_refl _)

theorem n_bound {cs : Raw} (h : Three cs) :
    0<strongN cs ∧ (strongN cs).toNat ≤ 1620*cs.length+676 := by
  have e := strong_size h
  have t := Int.toNat_of_nonneg (show 0≤strongN cs by omega)
  omega

theorem word_bound {cs : Raw} (h : Three cs) :
    (strongWord cs).length < (strongN cs).toNat := by
  have e := (strong_candidate h).2.2
  have z := strong_size h
  have a := Int.toNat_of_nonneg (show 0≤strongN cs by omega)
  omega

def maxOutput (l : Nat) : Nat :=
  let n := 1620*l+676
  n+1+2*(n+1)+n*n*(2*(n+1))+n*(2+(n+1))

theorem output_bound {cs : Raw} (h : Three cs) :
    (strongN cs).toNat+1+2*width (strongN cs)+(boardData cs).length+(wordData cs).length
      ≤ maxOutput cs.length := by
  have u := (n_bound h).2
  have v : width (strongN cs) ≤ 1620*cs.length+676+1 :=
    Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) u)
  have z := word_bound h
  have r := Nat.mul_le_mul (Nat.mul_le_mul u u) (Nat.mul_le_mul_left 2 v)
  have t := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt z) u) (Nat.add_le_add_left v 2)
  rw [boardData,wordData,writeBoard_size,writeWord_size]
  dsimp only [maxOutput]
  omega

def pack (cs : Raw) : Bits :=
  let n := strongN cs
  unary n.toNat ++ (digits (strongK cs).toNat (width n) ++
    (digits (strongWord cs).length (width n) ++ (wordData cs ++ boardData cs)))

theorem pack_size {cs : Raw} (h : Three cs) : (pack cs).length ≤ maxOutput cs.length := by
  have e := output_bound h
  simp only [pack,List.length_append,unary_size,digits_size]
  omega

theorem unpack_pack {cs : Raw} (h : Three cs) :
    unpack (pack cs)=
      ⟨strongN cs,strongK cs,strongWord cs,readBoard (strongN cs) (boardData cs)⟩ := by
  have z := strong_size h
  have n := Int.toNat_of_nonneg (show 0≤strongN cs by omega)
  have k := Int.toNat_of_nonneg z.1
  have kd := digit_bound (n:=strongN cs) (i:=strongK cs) ⟨z.1,by omega⟩
  have ld : (strongWord cs).length < 2^width (strongN cs) :=
    Nat.lt_trans (word_bound h) Nat.lt_log2_self
  have l : (strongWord cs).length*(2+width (strongN cs))=(wordData cs).length :=
    (writeWord_size _ _).symm
  simp only [unpack,pack,readUnary_spec,n,readDigits_spec kd,readDigits_spec ld,k,l,
    take_prefix,drop_prefix]
  rw [wordData,readWord_spec (strong_candidate h).1]

theorem packed_threshold {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    AtMost z.n z.position z.threshold ↔ RawSat cs := by
  rw [unpack_pack h]
  dsimp only
  rw [boardData,read_atMost (board_ok h),strong_threshold h]

theorem packed_optimal {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    Optimal z.n z.position z.word ↔ ¬RawSat cs := by
  rw [unpack_pack h]
  dsimp only
  rw [boardData,read_optimal (board_ok h)]
  exact strong_optimal h

theorem packed_promise {cs : Raw} (h : Three cs) :
    let z := unpack (pack cs)
    ProperGeodesic z.n z.word ∧ Legal z.n z.word ∧ Solves z.n z.position z.word ∧
    (z.word.length : Int)=z.threshold+2 ∧
    (AtMost z.n z.position z.threshold ∨ Optimal z.n z.position z.word) := by
  rw [unpack_pack h]
  dsimp only
  have e := strong_candidate h
  rw [boardData,read_solve (board_ok h),read_atMost (board_ok h),
    read_optimal (board_ok h),strong_threshold h,strong_optimal h]
  exact ⟨proper_subwords h,e.1,e.2.1,e.2.2,Classical.em _⟩

#print axioms pack_size
#print axioms unpack_pack
#print axioms packed_threshold
#print axioms packed_optimal
#print axioms packed_promise
end LoopLock.Sharp
