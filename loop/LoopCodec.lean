-- 把输入盘和候选词压成实际位流。边长由外层输入提供。
import LoopReader
namespace LoopLock
open Step

abbrev Bits := List Bool

def digits (x : Nat) : Nat → Bits
  | 0 => []
  | b+1 => decide (x%2=1) :: digits (x/2) b

def readDigits : Nat → Bits → Nat × Bits
  | 0, bs => (0,bs)
  | _+1, [] => (0,[])
  | b+1, d::bs =>
    let t := readDigits b bs
    (2*t.1+(if d then 1 else 0),t.2)

theorem digits_size (b x : Nat) : (digits x b).length=b := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih => simp [digits,ih]

theorem readDigits_spec {b x : Nat} (lt : x<2^b) (tail : Bits) :
    readDigits b (digits x b ++ tail) = (x,tail) := by
  induction b generalizing x with
  | zero =>
    simp at lt
    have z : x=0 := by omega
    rw [z]; rfl
  | succ b ih =>
    rw [Nat.pow_succ] at lt
    have small : x/2<2^b := by omega
    rw [digits,List.cons_append,readDigits]
    simp only [ih small,decide_eq_true_eq]
    split <;> simp only [Prod.mk.injEq,and_true] <;> omega

def width (n : Int) : Nat := n.toNat.log2+1

theorem digit_bound {n i : Int} (hi : 0 ≤ i ∧ i<n) : i.toNat < 2^width n := by
  have p := Nat.lt_log2_self (n:=n.toNat)
  have a := Int.toNat_of_nonneg hi.1
  have b := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  unfold width
  omega

def writeCell (n : Int) (p : Cell) : Bits :=
  digits p.1.toNat (width n) ++ digits p.2.toNat (width n)

def readCell (n : Int) (bs : Bits) : Cell :=
  let y := readDigits (width n) bs
  let x := readDigits (width n) y.2
  ((y.1 : Int),(x.1 : Int))

theorem writeCell_size (n : Int) (p : Cell) :
    (writeCell n p).length=2*width n := by
  rw [writeCell,List.length_append,digits_size,digits_size]
  omega

theorem readCell_spec {n : Int} {p : Cell} (h : inside n p) (tail : Bits) :
    readCell n (writeCell n p ++ tail) = p := by
  simp only [readCell,writeCell,List.append_assoc,readDigits_spec (digit_bound h.1),
    readDigits_spec (digit_bound h.2),Int.toNat_of_nonneg h.1.1,Int.toNat_of_nonneg h.2.1]

def blocks (f : Nat → Bits) : Nat → Bits
  | 0 => []
  | k+1 => f 0 ++ blocks (fun i => f (i+1)) k

theorem blocks_size {b : Nat} {f : Nat → Bits} (size : ∀ i, (f i).length=b) (k : Nat) :
    (blocks f k).length=k*b := by
  induction k generalizing f with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks,List.length_append,size,ih (f:=fun i => f (i+1)) (fun i => size _),
      Nat.succ_mul,Nat.add_comm]

theorem drop_leftover (k : Nat) (a z : Bits) :
    (a++z).drop (a.length+k)=z.drop k := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append]
    exact ih

theorem blocks_read {b k i : Nat} {f : Nat → Bits}
    (size : ∀ j, (f j).length=b) (p : i<k) (tail : Bits) :
    ∃ t, (blocks f k ++ tail).drop (i*b)=f i ++ t := by
  induction k generalizing i f with
  | zero => omega
  | succ k ih =>
    rw [blocks,List.append_assoc]
    cases i with
    | zero => rw [Nat.zero_mul]; exact ⟨_,rfl⟩
    | succ i =>
      have t := ih (i:=i) (f:=fun j => f (j+1)) (fun j => size _) (by omega)
      have z : (i+1)*b=(f 0).length+i*b := by rw [size,Nat.succ_mul,Nat.add_comm]
      rw [z,drop_leftover]
      exact t

def writeBoard (n : Int) (P : Board) : Bits :=
  blocks (fun i => blocks (fun j => writeCell n (P ((i : Int),(j : Int)))) n.toNat) n.toNat

def readBoard (n : Int) (bs : Bits) : Board :=
  fun p => readCell n ((bs.drop (p.1.toNat * (n.toNat*(2*width n)))).drop
      (p.2.toNat * (2*width n)))

theorem writeBoard_size (n : Int) (P : Board) :
    (writeBoard n P).length=n.toNat*n.toNat*(2*width n) := by
  rw [Nat.mul_assoc]
  exact blocks_size (fun _ => blocks_size (fun _ => writeCell_size _ _) _) _

theorem readBoard_spec {n : Int} {P : Board} (h : BoardPerm n P)
    (p : Cell) (hp : inside n p) :
    readBoard n (writeBoard n P) p=P p := by
  have a := Int.toNat_of_nonneg hp.1.1
  have b := Int.toNat_of_nonneg hp.2.1
  have c := Int.toNat_of_nonneg (show 0 ≤ n by unfold inside at hp; omega)
  let f := fun i j : Nat => writeCell n (P ((i : Int),(j : Int)))
  have row : ∀ i, (blocks (f i) n.toNat).length=n.toNat*(2*width n) :=
    fun i => blocks_size (fun _ => writeCell_size _ _) _
  have e := blocks_read (f:=fun i => blocks (f i) n.toNat) (i:=p.1.toNat)
      (k:=n.toNat) row (by unfold inside at hp; omega) []
  rw [List.append_nil] at e
  obtain ⟨r,hr⟩ := e
  obtain ⟨s,hs⟩ := blocks_read (f:=f p.1.toNat) (i:=p.2.toNat) (k:=n.toNat)
    (b:=2*width n) (fun j => writeCell_size _ _) (by unfold inside at hp; omega) r
  change readCell n (((blocks (fun i => blocks (f i) n.toNat) n.toNat).drop _).drop _) = _
  rw [hr,hs]
  dsimp only [f]
  rw [Int.toNat_of_nonneg hp.1.1,Int.toNat_of_nonneg hp.2.1,readCell_spec (h.valid _ hp)]

#print axioms readBoard_spec
#print axioms writeBoard_size
end LoopLock

namespace LoopLock
open Step

def writeWord (n : Int) : Word → Bits
  | [] => []
  | H i d::w => false::d::(digits i.toNat (width n) ++ writeWord n w)
  | V j d::w => true::d::(digits j.toNat (width n) ++ writeWord n w)

def readWord (n : Int) : Nat → Bits → Word
  | 0, _ => []
  | _+1, [] => []
  | _+1, [_] => []
  | k+1, axis::d::bs =>
    let t := readDigits (width n) bs
    (if axis then V (t.1 : Int) d else H (t.1 : Int) d)::readWord n k t.2

theorem writeWord_size (n : Int) (w : Word) :
    (writeWord n w).length = w.length*(2+width n) := by
  induction w with
  | nil => simp [writeWord]
  | cons s w ih =>
    cases s <;> simp only [writeWord,List.length_cons,List.length_append,digits_size,ih,
      Nat.succ_mul] <;> omega

theorem readWord_spec {n : Int} {w : Word} (h : Legal n w) :
    readWord n w.length (writeWord n w)=w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have rest := ih ⟨fun i d hi => h.row i d (List.mem_cons.mpr (Or.inr hi)),
       fun j d hj => h.col j d (List.mem_cons.mpr (Or.inr hj))⟩
    cases s with
    | H i d =>
      have z := h.row i d (List.mem_cons_self _ _)
      simp [writeWord,readWord,readDigits_spec (digit_bound z),Int.toNat_of_nonneg z.1,rest]
    | V j d =>
      have z := h.col j d (List.mem_cons_self _ _)
      simp [writeWord,readWord,readDigits_spec (digit_bound z),Int.toNat_of_nonneg z.1,rest]

def graphBitsOut (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) : Bits :=
  writeBoard n (graphBoard n vs es cap)

theorem read_solve {n : Int} {P : Board} (perm : BoardPerm n P) (w : Word) :
    Solves n (readBoard n (writeBoard n P)) w ↔ Solves n P w := by
  constructor
  · intro h p hp
    have e := h p hp
    rw [readBoard_spec perm p hp] at e
    exact e
  · intro h p hp
    rw [readBoard_spec perm p hp]
    exact h p hp

theorem read_atMost {n : Int} {P : Board} (perm : BoardPerm n P) (k : Int) :
    AtMost n (readBoard n (writeBoard n P)) k ↔ AtMost n P k := by
  unfold AtMost
  simp only [read_solve perm]

theorem read_optimal {n : Int} {P : Board} (perm : BoardPerm n P) (w : Word) :
    Optimal n (readBoard n (writeBoard n P)) w ↔ Optimal n P w := by
  unfold Optimal
  simp only [read_solve perm]

-- 已给定边长、候选词长时，位流长度为 2n²⌈log₂(n+1)⌉ 和 |w|(2+⌈log₂(n+1)⌉)。
theorem graph_bits_size {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs pi) :
    let w := undo (graphWord n vs es cap pi)
    (graphBitsOut n vs es cap).length = n.toNat*n.toNat*(2*width n) ∧
    (writeWord n w).length = w.length*(2+width n) ∧ w.length<n.toNat ∧
    readWord n w.length (writeWord n w)=w := by
  have solved := graph_solve g h ord
  refine ⟨writeBoard_size _ _,writeWord_size _ _,?_,readWord_spec solved.1⟩
  have e := solved.2.2
  have m := pieces_le es pi
  rw [ord.len g.points] at m
  have pos := (side_size h).1
  have natn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  unfold side at h
  unfold charge at e
  omega

theorem graph_bits_hamilton {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (hm : 0 < vs.length) :
    AtMost n (readBoard n (graphBitsOut n vs es cap))
      ((3*(cap : Int)-2)*(vs.length : Int)+2) ↔ Hamiltonian vs es := by
  rw [graphBitsOut,read_atMost (graph_perm g h),hamilton_reduction g h hm]

#print axioms graph_bits_hamilton
#print axioms graph_bits_size
end LoopLock
