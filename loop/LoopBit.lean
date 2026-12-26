-- 距离的次低位读出查询结果。把两个计数表作不交并，必要时附加一个二点分量校正余数。
import LoopOracle
namespace LoopLock.Query
open LoopLock.Compare LoopLock.SumGraph
open LoopLock.SAT (Raw unpack)
variable {α : Type} {b d : Nat} {t : Tree α}

def joined (t : Tree α) (f : α → Bool) : List Raw := all t ++ testA t f
def parityFix (A : Batch) : Batch := if A.vs.length%2=0 then A else plus pivot A
def part (t : Tree α) (f : α → Bool) := parityFix (stack (joined t f))
def bitN (t : Tree α) (f : α → Bool) := side (part t f).vs 4+2
def bitP (t : Tree α) (f : α → Bool) := graphBoard (bitN t f) (part t f).vs (part t f).es 4
def bitInstance (t : Tree α) (f : α → Bool) := encode (bitN t f) 0 [] (bitP t f)

theorem fix_profile {A : Batch} {a u : Nat} (p : Profile A a u) :
    Valid (parityFix A) ∧ (parityFix A).vs.length=A.vs.length+2*(A.vs.length%2) ∧
    pc (parityFix A).vs (parityFix A).es=a+u+A.vs.length%2 := by
  unfold parityFix
  split
  · exact ⟨p.valid,by omega,by rw [p.cost]; omega⟩
  · refine ⟨pivotOk.plusOk p.valid,?_,?_⟩
    · dsimp only [plus]
      rw [union_length,show pivot.vs.length=2 from rfl]; omega
    · dsimp only [plus]
      rw [sum_pc pivotOk.graph.points p.valid.graph.points,pivotCost,p.cost]; omega

theorem joined_proper (h : Bounded b d t) (f : α → Bool) : Proper (joined t f) :=
  fun cs m => (mem_cat.mp m).elim (proper h _ cs) (proper h _ cs)

theorem bit_graph (h : Bounded b d t) (f : α → Bool) :
    Graph (part t f).vs (part t f).es 4 :=
  (fix_profile (profile (joined_proper h f))).1.graph

theorem bit_side (t : Tree α) (f : α → Bool) :
    side (part t f).vs 4 ≤ bitN t f := by unfold bitN; omega

theorem bit_odd (t : Tree α) (f : α → Bool) : 3≤bitN t f ∧ bitN t f%2=1 := by
  unfold bitN side; omega

theorem bit_perm (h : Bounded b d t) (f : α → Bool) : BoardPerm (bitN t f) (bitP t f) :=
  graph_perm (bit_graph h f) (bit_side _ _)

theorem bit_reach (h : Bounded b d t) (f : α → Bool) : Reachable (bitN t f) (bitP t f) :=
  graph_reachable (bit_graph h f) (bit_side _ _)

theorem bit_distance (h : Bounded b d t) (f : α → Bool) :
    distance (bitN t f) (bitP t f) (bit_reach h f) % 4 = if f (answer t) then 2 else 0 := by
  have g := graph_distance (bit_graph h f) (bit_side _ _)
  have z := (fix_profile (profile (joined_proper h f))).2
  change (part t f).vs.length=_ ∧ pc (part t f).vs (part t f).es=_ at z
  have l : (joined t f).length=2*(outputs t).length := by
    rw [joined,all,testA,List.length_append,compile_length,compile_length]; omega
  have u : uCount (joined t f)=2*position t+(if f (answer t) then 1 else 0) := by
    rw [joined,all,testA,uCat,uCompile,uCompile]
    cases f (answer t) <;> simp <;> omega
  have eq := z.2
  rw [l,u] at eq
  unfold bitP
  cases e : f (answer t) <;> simp [e] at eq ⊢ <;> omega

theorem packed_reach (h : Bounded b d t) (f : α → Bool) :
    let z := unpack (bitInstance t f)
    Reachable z.n z.position :=
  unpack_reachable (by have := bit_odd t f; omega)
    (Nat.zero_le _) (Nat.zero_le _) (nilLegal _) (bit_perm h f) (bit_reach h f)

theorem oracle_bit (h : Bounded b d t) (f : α → Bool) :
    measure (unpack (bitInstance t f)) (packed_reach h f) % 4 = if f (answer t) then 2 else 0 := by
  have pos : 0≤bitN t f := by have := bit_odd t f; omega
  have e := unpack_measure pos (k:=0) (w:=[]) (Nat.zero_le _) (Nat.zero_le _)
    (nilLegal _) (bit_perm h f) (bit_reach h f)
  unfold bitInstance
  rw [e]
  exact bit_distance h f

theorem size_append (xs ys : List Raw) : size (xs++ys)=size xs+size ys := by
  induction xs with
  | nil => simp [size]
  | cons cs xs ih => rw [List.cons_append,size,size,ih]; omega

theorem bit_size (h : Bounded b d t) (f : α → Bool) :
    (bitInstance t f).length≤bitSize (2592*batchBound b d+27) := by
  have l := batch_le h (fun _ => true)
  have r := batch_le h (fun v => !(f v))
  have k : size (joined t f) ≤ 2*batchBound b d := by
    rw [joined,all,testA,size_append]; omega
  have m := stack_size (joined_proper h f)
  have t' := (fix_profile (profile (joined_proper h f))).2.1
  have z := Int.toNat_of_nonneg (show 0≤bitN t f by have := bit_odd t f; omega)
  unfold bitInstance
  apply encode_size (w:=[]) _ (Nat.zero_le _)
  unfold bitN side part at z ⊢
  omega

#print axioms oracle_bit
#print axioms bit_size
end LoopLock.Query
