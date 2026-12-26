-- 同一盘的两列正向单位步中，承诺恰有一步能作为最短解开头。
import LoopTwin
namespace LoopLock.Compare
open LoopLock.Sharp Step
open LoopLock.SAT (unpack Raw)
variable {A B : Batch} {a b u v : Nat}

def tCap (A B : Batch) := (pairV A B).length+2
def tN (A B : Batch) := side (pairV A B) (tCap A B)+2
def tP (A B : Batch) := graphBoard (tN A B) (pairV A B) (pairE A B) (tCap A B)
def tCol (A B : Batch) := privateCol (slots (pairV A B) (pairE A B) (tCap A B))
def tMoves (A B : Batch) := [V (tCol A B marker) true,V (tCol A B other) true]
def tBits (A B : Batch) := encode (tN A B) 0 (tMoves A B) (tP A B)

theorem tGraph (x : Valid A) (y : Valid B) : Graph (pairV A B) (pairE A B) (tCap A B) :=
  joined_graph (pivotOk.plusOk x) (pivotOk.plusOk y)

theorem tLength (A B : Batch) : (pairV A B).length=4+A.vs.length+B.vs.length := by
  change (SumGraph.unionV (SumGraph.unionV pivot.vs A.vs) (SumGraph.unionV pivot.vs B.vs)).length=_
  rw [SumGraph.union_length,SumGraph.union_length,SumGraph.union_length,
    show pivot.vs.length=2 from rfl]
  omega

theorem tSize (A B : Batch) : 2≤(pairV A B).length := by rw [tLength]; omega

theorem tShort (A B : Batch) : side (pairV A B) (tCap A B)+1<tN A B := by unfold tN; omega
theorem tSide (A B : Batch) : side (pairV A B) (tCap A B)≤tN A B := by unfold tN; omega

theorem tPerm (x : Valid A) (y : Valid B) : BoardPerm (tN A B) (tP A B) :=
  graph_perm (tGraph x y) (tSide _ _)

theorem tReach (x : Valid A) (y : Valid B) : Reachable (tN A B) (tP A B) :=
  graph_reachable (tGraph x y) (tSide _ _)

theorem tSlots (x : Valid A) (y : Valid B) :
    let ss := slots (pairV A B) (pairE A B) (tCap A B)
    (marker,marker) ∈ ss ∧ (other,other) ∈ ss := by
  have ma : marker ∈ pairV A B := by
    rw [pairV,pivot_points]; exact List.mem_cons_self _ _
  have mb := ((right_order x y).members other).mp (List.mem_cons_self _ _)
  exact ⟨private_mem ma (reserve_port (pivotOk.plusOk x) (pivotOk.plusOk y)),
    private_mem mb (reserve_port (pivotOk.plusOk x) (pivotOk.plusOk y))⟩

theorem tDifferent (x : Valid A) (y : Valid B) : tCol A B marker≠tCol A B other := by
  intro e
  obtain ⟨m,r⟩ := tSlots x y
  have z := Network.code_inj m r e
  have f := congrArg Prod.fst z
  exact (show marker≠other by decide) f

theorem tLegal (x : Valid A) (y : Valid B) : Legal (tN A B) (tMoves A B) := by
  have s := columns_fit (tGraph x y) (tSide A B)
  obtain ⟨m,r⟩ := tSlots x y
  exact (down_legal (private_valid s m)).append (down_legal (private_valid s r))

theorem tBounds (A B : Batch) : 0≤tN A B ∧ (tMoves A B).length≤(tN A B).toNat := by
  have z := Int.toNat_of_nonneg (Int.le_of_lt (side_size (tSide A B)).1)
  have a := (side_size (vs:=pairV A B) (cap:=tCap A B) (Int.le_refl _)).1
  have h : 3≤tN A B := by unfold tN; omega
  rw [show (tMoves A B).length=2 from rfl]
  exact ⟨by omega,by omega⟩

theorem tFirst (p : Profile A a u) (q : Profile B b v) :
    (starts (tN A B) (tP A B) (V (tCol A B marker) true) ↔ v<u) ∧
    (starts (tN A B) (tP A B) (V (tCol A B other) true) ↔ u<v) := by
  obtain ⟨m,r⟩ := tSlots p.valid q.valid
  have g := tGraph p.valid q.valid
  have t := twin_ports p q
  exact ⟨(private_first g (tShort A B) (tSize A B) m).trans t.1,
    (private_first g (tShort A B) (tSize A B) r).trans t.2⟩

theorem tPacked (p : Profile A a u) (q : Profile B b v) :
    let z := unpack (tBits A B)
    z.word=tMoves A B ∧ tCol A B marker≠tCol A B other ∧ Legal z.n z.word ∧
    Reachable z.n z.position ∧
    (starts z.n z.position (V (tCol A B marker) true) ↔ v<u) ∧
    (starts z.n z.position (V (tCol A B other) true) ↔ u<v) := by
  have l := tLegal p.valid q.valid
  have h := tBounds A B
  have perm := tPerm p.valid q.valid
  have reach := unpack_reachable h.1 (k:=0) (Nat.zero_le _) h.2 l perm (tReach p.valid q.valid)
  rw [tBits,unpack_encode h.1 (Nat.zero_le _) h.2 l]
  rw [unpack_encode h.1 (Nat.zero_le _) h.2 l] at reach
  dsimp only
  refine ⟨rfl,tDifferent p.valid q.valid,l,reach,?_⟩
  simp only [starts,read_optimal perm]
  exact tFirst p q

#print axioms tPacked
end LoopLock.Compare

namespace LoopLock.Query
open LoopLock.Compare
open LoopLock.SAT (unpack)
open LoopLock.Sharp (starts)
open Step

variable {α : Type} {b d : Nat} {t : Tree α}
def testPartA (t : Tree α) (f : α → Bool) := stack (testA t f)
def testPartB (t : Tree α) (f : α → Bool) := stack (testB t f)
def twinInstance (t : Tree α) (f : α → Bool) := tBits (testPartA t f) (testPartB t f)

theorem answer_pair (t : Tree α) (f : α → Bool) :
    (uCount (testB t f)<uCount (testA t f) ↔ f (answer t)=true) ∧
    (uCount (testA t f)<uCount (testB t f) ↔ f (answer t)=false) := by
  rw [testA,testB,uCompile,uCompile]
  cases f (answer t) <;> simp <;> omega

theorem oracle_twin (h : Bounded b d t) (f : α → Bool) :
    let z := unpack (twinInstance t f)
    Reachable z.n z.position ∧ Legal z.n z.word ∧
    ∃ i j, i≠j ∧ z.word=[V i true,V j true] ∧
      (starts z.n z.position (V i true) ↔ f (answer t)=true) ∧
      (starts z.n z.position (V j true) ↔ f (answer t)=false) := by
  obtain ⟨w,diff,legal,reach,l,r⟩ := tPacked (profile (proper h (fun v => !(f v))))
    (profile (proper h f))
  have e := answer_pair t f
  exact ⟨reach,legal,_,_,diff,w,l.trans e.1,r.trans e.2⟩

theorem twin_size (h : Bounded b d t) (f : α → Bool) :
    (twinInstance t f).length≤bitSize (maxN (2*batchBound b d+1)) := by
  have x := stack_size (proper h (fun v => !(f v)))
  have y := stack_size (proper h f)
  have a := batch_le h (fun v => !(f v))
  have c := batch_le h f
  let L := testPartA t f
  let R := testPartB t f
  have m : (pairV L R).length ≤ maxM (2*batchBound b d+1) := by
    dsimp only [L,R,testPartA,testPartB,testA,testB]
    rw [tLength,maxM]
    omega
  have z := Nat.mul_le_mul m (Nat.add_le_add_right m 2)
  have n := Int.toNat_of_nonneg (tBounds L R).1
  apply encode_size _ (tBounds L R).2
  unfold tN side tCap at n ⊢
  unfold maxN
  omega

#print axioms oracle_twin
#print axioms twin_size
end LoopLock.Query
