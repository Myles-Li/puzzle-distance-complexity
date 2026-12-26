-- 所有判定及函数版输出共用同一个自描述位流。未使用的阈值为零，未使用的解字为空。
import LoopCompare
namespace LoopLock.Compare
open LoopLock.SAT (unary unary_size readUnary_spec take_prefix drop_prefix unpack Instance)
open LoopLock.Sharp (starts)

def encode (n : Int) (k : Nat) (w : Word) (P : Board) : Bits :=
  unary n.toNat ++ (digits k (width n) ++ (digits w.length (width n) ++
    (writeWord n w ++ writeBoard n P)))

def bitSize (N : Nat) := N+1+2*(N+1)+N*(2+(N+1))+N*N*(2*(N+1))

variable {n : Int} {k N : Nat} {w : Word} {P : Board}

theorem encode_size (bound : n.toNat≤N) (short : w.length≤n.toNat) :
    (encode n k w P).length≤bitSize N := by
  have b : width n≤N+1 := Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) bound)
  have wb := Nat.mul_le_mul (Nat.le_trans short bound) (Nat.add_le_add_left b 2)
  have pb := Nat.mul_le_mul (Nat.mul_le_mul bound bound) (Nat.mul_le_mul_left 2 b)
  simp only [encode,bitSize,List.length_append,unary_size,digits_size,
    writeWord_size,writeBoard_size]
  omega

theorem unpack_encode (hn : 0≤n) (hk : k ≤ n.toNat)
    (short : w.length ≤ n.toNat) (leg : Legal n w) :
    unpack (encode n k w P)=⟨n,(k:Int),w,readBoard n (writeBoard n P)⟩ := by
  have kt : k<2^width n := Nat.lt_of_le_of_lt hk Nat.lt_log2_self
  have wt : w.length<2^width n := Nat.lt_of_le_of_lt short Nat.lt_log2_self
  have l : w.length*(2+width n)=(writeWord n w).length := (writeWord_size _ _).symm
  simp only [unpack,encode,readUnary_spec,Int.toNat_of_nonneg hn,readDigits_spec kt,
    readDigits_spec wt,l,take_prefix,drop_prefix]
  rw [readWord_spec leg]

theorem unpack_solve (hn : 0≤n) (hk : k ≤ n.toNat)
    (short : w.length ≤ n.toNat) (leg : Legal n w) (perm : BoardPerm n P) (v : Word) :
    let z := unpack (encode n k w P)
    Solves z.n z.position v ↔ Solves n P v := by
  rw [unpack_encode hn hk short leg]
  exact read_solve perm v

theorem unpack_reachable (hn : 0≤n) (hk : k ≤ n.toNat)
    (short : w.length ≤ n.toNat) (leg : Legal n w) (perm : BoardPerm n P) (r : Reachable n P) :
    let z := unpack (encode n k w P)
    Reachable z.n z.position := by
  obtain ⟨_,v,l,s,_⟩ := r
  rw [unpack_encode hn hk short leg]
  exact ⟨_,v,l,(read_solve perm v).mpr s,rfl⟩

noncomputable def measure (z : Instance) (r : Reachable z.n z.position) : Nat :=
  distance z.n z.position r

theorem unpack_measure (hn : 0≤n) (hk : k ≤ n.toNat)
    (short : w.length ≤ n.toNat) (leg : Legal n w) (perm : BoardPerm n P) (r : Reachable n P) :
    measure (unpack (encode n k w P)) (unpack_reachable hn hk short leg perm r)=distance n P r := by
  have eq : Feasible (unpack (encode n k w P)).n (unpack (encode n k w P)).position =
      Feasible n P := by
    rw [unpack_encode hn hk short leg]
    funext j
    apply propext
    simp only [Feasible,read_solve perm]
  dsimp only [measure,distance]
  rw [eq]

theorem nilLegal (n : Int) : Legal n [] := by
  constructor <;> simp [validRows]

#print axioms unpack_measure
#print axioms encode_size
end LoopLock.Compare
