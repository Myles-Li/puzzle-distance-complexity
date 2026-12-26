-- 首步、相邻盘比较与单盘计数均通过独立解码器后再陈述。
import LoopCommonPack
namespace LoopLock.Compare
open LoopLock.SAT (Raw unpack)
open LoopLock.Sharp (first starts)

def firstBits (xs ys : List Raw) := encode (n xs ys) 0 [step xs ys] (board xs ys)
def nextBits (xs ys : List Raw) := encode (n xs ys) 0 [] (next xs ys)
def countBits (xs : List Raw) := encode (countN xs) 0 [] (countP xs)

variable {xs ys : List Raw}
theorem one_length (xs ys : List Raw) : [step xs ys].length≤(n xs ys).toNat := by
  have h := cmp_positive xs ys
  have := Int.toNat_of_nonneg (Int.le_of_lt h)
  rw [List.length_cons,List.length_nil]
  omega

theorem compare_size (p : Proper xs) (q : Proper ys) :
    (firstBits xs ys).length≤bitSize (maxN (size xs+size ys)) ∧
    (nextBits xs ys).length≤bitSize (maxN (size xs+size ys)) :=
  ⟨encode_size (cmp_size p q) (one_length xs ys),encode_size (cmp_size p q) (Nat.zero_le _)⟩

theorem packed_first (p : Proper xs) (q : Proper ys) :
    let z := unpack (firstBits xs ys)
    starts z.n z.position (first z.word) ↔ uCount ys ≤ uCount xs := by
  rw [firstBits,unpack_encode (Int.le_of_lt (cmp_positive xs ys)) (Nat.zero_le _)
    (one_length xs ys) (cmp_legal p q)]
  dsimp only
  simp only [starts,first,read_optimal (cmp_perm p q)]
  exact cmp_first p q

theorem first_reach (p : Proper xs) (q : Proper ys) :
    let z := unpack (firstBits xs ys)
    Reachable z.n z.position := unpack_reachable (Int.le_of_lt (cmp_positive xs ys))
      (Nat.zero_le _) (one_length xs ys) (cmp_legal p q) (cmp_perm p q) (cmp_reachable p q)

theorem next_reach (p : Proper xs) (q : Proper ys) :
    let z := unpack (nextBits xs ys)
    Reachable z.n z.position := unpack_reachable (Int.le_of_lt (cmp_positive xs ys))
      (Nat.zero_le _) (Nat.zero_le _) (nilLegal _) (next_perm p q) (next_reachable p q)

theorem packed_adjacent (p : Proper xs) (q : Proper ys) :
    let d := measure (unpack (firstBits xs ys)) (first_reach p q)
    let k := measure (unpack (nextBits xs ys)) (next_reach p q)
    (k+1=d ↔ uCount ys≤uCount xs) ∧ (k=d+1 ↔ uCount xs<uCount ys) := by
  have pos := Int.le_of_lt (cmp_positive xs ys)
  have e := unpack_measure pos (k:=0) (Nat.zero_le _) (one_length xs ys)
    (cmp_legal p q) (cmp_perm p q) (cmp_reachable p q)
  have f := unpack_measure pos (k:=0) (w:=[]) (Nat.zero_le _) (Nat.zero_le _)
    (nilLegal _) (next_perm p q) (next_reachable p q)
  dsimp only [firstBits,nextBits]
  rw [e,f]
  exact cmp_adjacent p q

theorem count_perm (p : Proper xs) : BoardPerm (countN xs) (countP xs) :=
  graph_perm (profile p).valid.graph (by unfold countN; omega)

theorem count_reach (p : Proper xs) :
    let z := unpack (countBits xs)
    Reachable z.n z.position := unpack_reachable (by have := count_size p; omega)
      (Nat.zero_le _) (Nat.zero_le _) (nilLegal _) (count_perm p) (count_reachable p)

theorem count_bit_size (p : Proper xs) : (countBits xs).length≤bitSize (1296*size xs+3) := by
  have e := count_size p
  have := Int.toNat_of_nonneg (show 0≤countN xs by omega)
  exact encode_size (by omega) (Nat.zero_le _)

theorem packed_count (p : Proper xs) :
    (measure (unpack (countBits xs)) (count_reach p) : Int)=
      10*((stack xs).vs.length : Int)+2*(xs.length : Int)+2*(uCount xs : Int) := by
  have pos : 0≤countN xs := by have := count_size p; omega
  have e := unpack_measure pos (k:=0) (w:=[]) (Nat.zero_le _) (Nat.zero_le _)
    (nilLegal _) (count_perm p) (count_reachable p)
  dsimp only [countBits]
  rw [e]
  exact exact_count p

#print axioms packed_first
#print axioms packed_adjacent
#print axioms packed_count
#print axioms compare_size
#print axioms count_bit_size
end LoopLock.Compare
