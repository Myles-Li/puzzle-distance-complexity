-- SAT-UNSAT 的比特级精确距离归约。阈值一定在边长范围内。
import LoopCommonPack
namespace LoopLock.SumGraph
open LoopLock.SAT (Raw Three RawSat unpack)
open LoopLock.Compare (encode nilLegal measure bitSize encode_size unpack_reachable unpack_encode unpack_measure)
open LoopLock.Sparse (vertex_pair mSize)
variable {xs ys : Raw}

def pairBits (xs ys : Raw) := encode (pairN xs ys) (pairK xs ys).toNat [] (pairP xs ys)

theorem pair_bound (xs ys : Raw) :
    0<pairN xs ys ∧ 0≤pairK xs ys ∧ pairK xs ys<pairN xs ys := by
  have a := vertex_pair xs
  have b := vertex_pair (pair xs ys)
  unfold mSize at a b
  simp only [pairN,pairK,side,pairV,union_length]
  omega

theorem pair_perm (h : Three xs) (k : Three ys) : BoardPerm (pairN xs ys) (pairP xs ys) :=
  graph_perm (graph_pair h k) (Int.le_refl _)

theorem pairBits_size (h : Three xs) (k : Three ys) :
    (pairBits xs ys).length≤bitSize (2592*xs.length+1296*ys.length+1081) := by
  have t := pair_size h k
  have := Int.toNat_of_nonneg (Int.le_of_lt (pair_bound xs ys).1)
  exact encode_size (by omega) (Nat.zero_le _)

theorem pairK_ok (xs ys : Raw) : (pairK xs ys).toNat ≤ (pairN xs ys).toNat := by
  have e := pair_bound xs ys
  have := Int.toNat_of_nonneg e.2.1
  have := Int.toNat_of_nonneg (Int.le_of_lt e.1)
  omega

theorem pairBits_reach (h : Three xs) (k : Three ys) :
    let z := unpack (pairBits xs ys)
    Reachable z.n z.position :=
  unpack_reachable (Int.le_of_lt (pair_bound xs ys).1) (pairK_ok xs ys)
    (Nat.zero_le _) (nilLegal _) (pair_perm h k) (pair_reachable h k)

theorem packed_pair (h : Three xs) (k : Three ys) :
    (measure (unpack (pairBits xs ys)) (pairBits_reach h k) : Int)=(unpack (pairBits xs ys)).threshold
      ↔ RawSat xs ∧ ¬RawSat ys := by
  have t := pair_bound xs ys
  have e := unpack_measure (w:=[]) (Int.le_of_lt t.1) (pairK_ok xs ys)
    (Nat.zero_le _) (nilLegal _) (pair_perm h k) (pair_reachable h k)
  unfold pairBits
  rw [e,unpack_encode (w:=[]) (Int.le_of_lt t.1) (pairK_ok xs ys) (Nat.zero_le _) (nilLegal _)]
  dsimp only
  rw [Int.toNat_of_nonneg t.2.1]
  exact exact_pair h k

#print axioms pairBits_size
#print axioms packed_pair
end LoopLock.SumGraph
