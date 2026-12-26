-- 深度 d、每次至多 b 个子句的显式查询树。每个编译公式的子句数至多 (2b+1)·2^d。
import LoopQueries
namespace LoopLock.Query
open LoopLock.Compare LoopLock.SumGraph
open LoopLock.SAT (Raw Three RawSat)
open Tree
variable {α : Type}

def Bounded (b : Nat) : Nat → Tree α → Prop
  | _,leaf _ => True
  | 0,ask _ _ _ => False
  | d+1,ask f no yes => Three f ∧ f.length≤b ∧ Bounded b d no ∧ Bounded b d yes

def widthBound (b d : Nat) := (2*b+1)*2^d
def batchBound (b d : Nat) := 2^d*(widthBound b d+1)

theorem leaves_le {b d : Nat} {t : Tree α} (h : Bounded b d t) :
    (outputs t).length≤2^d := by
  induction t generalizing d with
  | leaf =>
    change 1≤2^d
    exact Nat.pow_pos (by decide)
  | ask q no yes a e =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      have l := a h.2.2.1
      have r := e h.2.2.2
      rw [outputs,List.length_append,Nat.pow_succ]
      omega

theorem compile_bound {b d : Nat} {t : Tree α} (h : Bounded b d t) (f : α → Bool) :
    ∀ cs, cs ∈ compile f t → Three cs ∧ cs.length+2*b≤widthBound b d := by
  induction t generalizing d with
  | leaf v =>
    intro cs m
    simp [compile] at m
    subst cs
    have u : 2*b+1≤widthBound b d := by
      have a : 1≤2^d := by exact Nat.pow_pos (by decide)
      have e := Nat.mul_le_mul_left (2*b+1) a
      rw [Nat.mul_one] at e
      exact e
    split <;> simp [Three] <;> omega
  | ask q no yes a e =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      have len := h.2.1
      intro cs m
      rw [compile,mem_cat] at m
      rw [widthBound,Nat.pow_succ,←Nat.mul_assoc]
      rcases m with m|m
      · obtain ⟨y,hy,z⟩ := List.mem_map.mp m
        subst cs
        have v := a h.2.2.1 y hy
        refine ⟨disj_three h.1 v.1,?_⟩
        have l := v.2
        unfold widthBound at l
        rw [disj_len]
        omega
      · obtain ⟨y,hy,z⟩ := List.mem_map.mp m
        subst cs
        have v := e h.2.2.2 y hy
        refine ⟨pair_three h.1 v.1,?_⟩
        have l := v.2
        unfold widthBound at l
        rw [pair_length]
        omega

theorem size_le {w : Nat} {xs : List Raw} (h : ∀ cs, cs ∈ xs → cs.length≤w) :
    size xs ≤ xs.length*(w+1) := by
  induction xs with
  | nil => simp [size]
  | cons cs xs ih =>
    have a := h cs (List.mem_cons_self _ _)
    have b := ih (fun y m => h y (List.mem_cons.mpr (Or.inr m)))
    rw [size,List.length_cons,Nat.succ_mul]
    omega

theorem proper {b d : Nat} {t : Tree α} (h : Bounded b d t) (f : α → Bool) :
    Proper (compile f t) := fun cs m => (compile_bound h f cs m).1

theorem batch_le {b d : Nat} {t : Tree α} (h : Bounded b d t) (f : α → Bool) :
    size (compile f t) ≤ batchBound b d := by
  have a : ∀ cs, cs ∈ compile f t → cs.length≤widthBound b d := by
    intro cs m
    have := (compile_bound h f cs m).2
    omega
  have z := size_le a
  rw [compile_length] at z
  exact Nat.le_trans z (Nat.mul_le_mul_right _ (leaves_le h))

#print axioms compile_bound
#print axioms batch_le
end LoopLock.Query
