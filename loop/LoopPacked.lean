-- 将 n、阈值、候选长度、候选字和盘串成单一位流，证明读回和判定。
import LoopSize
namespace LoopLock.SAT
open LoopLock

def unary : Nat → Bits
  | 0 => [false]
  | k+1 => true :: unary k

def readUnary : Bits → Nat × Bits
  | [] => (0,[])
  | false::tail => (0,tail)
  | true::tail =>
    let u := readUnary tail
    (u.1+1,u.2)

theorem unary_size (k : Nat) : (unary k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unary,List.length_cons,ih]

theorem readUnary_spec (k : Nat) (tail : Bits) : readUnary (unary k++tail)=(k,tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unary,List.cons_append,readUnary]
    simp only [ih]

theorem take_prefix (xs ys : Bits) : (xs++ys).take xs.length=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x::(xs++ys).take xs.length=x::xs
    rw [ih]

theorem drop_prefix (xs ys : Bits) : (xs++ys).drop xs.length=ys := drop_leftover 0 _ _

structure Instance where
  n : Int
  threshold : Int
  word : Word
  position : Board

def pack (cs : Raw) : Bits :=
  let n := sideN cs
  unary n.toNat ++ (digits (cutoff cs).toNat (width n) ++
    (digits (candidate cs).length (width n) ++ (wordData cs ++ boardData cs)))

def unpack (bs : Bits) : Instance :=
  let header := readUnary bs
  let n := (header.1 : Int)
  let k := readDigits (width n) header.2
  let l := readDigits (width n) k.2
  let wordLength := l.1*(2+width n)
  ⟨n,(k.1 : Int),readWord n l.1 (l.2.take wordLength),readBoard n (l.2.drop wordLength)⟩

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
end LoopLock.SAT
