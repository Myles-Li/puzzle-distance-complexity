-- 逐点恢复任意深度受限的三文字 SAT 查询树输出。预处理与后处理都不调用可满足性测试。
import LoopQuerySize
namespace LoopLock.Query
open LoopLock.Compare
open LoopLock.SAT (Raw unpack)
open LoopLock.Sharp (first starts)

variable {α : Type} {b d : Nat} {t : Tree α}

def all (t : Tree α) := compile (fun _ => true) t
def valueInstance (t : Tree α) := countBits (all t)

def recover (t : Tree α) (x : Nat) : Option α :=
  let xs := all t
  (outputs t).get? ((x-10*(stack xs).vs.length-2*xs.length)/2)

theorem value_reach (h : Bounded b d t) :
    let z := unpack (valueInstance t)
    Reachable z.n z.position := count_reach (proper h _)

theorem value_recovers (h : Bounded b d t) :
    recover t (measure (unpack (valueInstance t)) (value_reach h))=some (answer t) := by
  have e := packed_count (proper h (fun _ => true))
  have k : uCount (all t)=position t := by simp [all,uCompile]
  change (measure (unpack (valueInstance t)) (value_reach h) : Int)=
    10*((stack (all t)).vs.length:Int)+2*((all t).length:Int)+2*(uCount (all t):Int) at e
  rw [k] at e
  have i : (measure (unpack (valueInstance t)) (value_reach h)-
      10*(stack (all t)).vs.length-2*(all t).length)/2=position t := by omega
  dsimp only [recover]
  rw [i]
  exact route_output _

def testA (t : Tree α) (f : α → Bool) := compile (fun v => !(f v)) t
def testB (t : Tree α) (f : α → Bool) := compile f t

theorem compare_answer (t : Tree α) (f : α → Bool) :
    uCount (testB t f) ≤ uCount (testA t f) ↔ f (answer t)=true := by
  rw [testB,testA,uCompile,uCompile]
  cases f (answer t) <;> simp <;> omega

def firstInstance (t : Tree α) (f : α → Bool) := firstBits (testA t f) (testB t f)
def neighborInstance (t : Tree α) (f : α → Bool) := nextBits (testA t f) (testB t f)

theorem oracle_first (h : Bounded b d t) (f : α → Bool) :
    let z := unpack (firstInstance t f)
    starts z.n z.position (first z.word) ↔ f (answer t)=true :=
  (packed_first (proper h _) (proper h _)).trans (compare_answer t f)

theorem oracle_neighbor (h : Bounded b d t) (f : α → Bool) :
    let z := measure (unpack (firstInstance t f)) (first_reach (proper h _) (proper h _))
    let y := measure (unpack (neighborInstance t f)) (next_reach (proper h _) (proper h _))
    (y+1=z ↔ f (answer t)=true) ∧ (y=z+1 ↔ f (answer t)=false) := by
  have e := packed_adjacent (proper h (fun v => !(f v))) (proper h f)
  have c := compare_answer t f
  refine ⟨e.1.trans c,e.2.trans ?_⟩
  change uCount (testA t f)<uCount (testB t f) ↔ _
  rw [←Nat.not_le,c]
  cases f (answer t) <;> simp <;> omega

theorem bitSize_mono {i j : Nat} (h : i≤j) : bitSize i≤bitSize j := by
  have r := Nat.mul_le_mul h (Nat.add_le_add_left (Nat.add_le_add_right h 1) 2)
  have e := Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h 1))
  unfold bitSize
  omega

theorem maxN_mono {i j : Nat} (h : i≤j) : maxN i≤maxN j := by
  have t : maxM i≤maxM j := by unfold maxM; omega
  have z := Nat.mul_le_mul t (Nat.add_le_add_right t 2)
  unfold maxN
  omega

theorem value_size (h : Bounded b d t) :
    (valueInstance t).length≤bitSize (1296*batchBound b d+3) := by
  apply Nat.le_trans (count_bit_size (proper h (fun _ => true)))
  apply bitSize_mono
  have := batch_le h (fun _ => true)
  omega

theorem decision_size (h : Bounded b d t) (f : α → Bool) :
    let M := bitSize (maxN (2*batchBound b d))
    (firstInstance t f).length≤M ∧ (neighborInstance t f).length≤M := by
  have q := compare_size (proper h (fun v => !(f v))) (proper h f)
  have t : size (testA t f)+size (testB t f)≤2*batchBound b d := by
    have := batch_le h (fun v => !(f v))
    have := batch_le h f
    unfold testA testB
    omega
  have z := bitSize_mono (maxN_mono t)
  exact ⟨Nat.le_trans q.1 z,Nat.le_trans q.2 z⟩

#print axioms value_recovers
#print axioms oracle_first
#print axioms oracle_neighbor
#print axioms value_size
#print axioms decision_size
end LoopLock.Query
