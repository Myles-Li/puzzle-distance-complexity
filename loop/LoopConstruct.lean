-- 公式正向算法。每个子句选择至多一处绕行，w j 越界时不绕行。
import LoopFormula
import LoopTrack
namespace LoopLock.SAT
open LoopLock Network Node

abbrev Truth := Nat → Bool
abbrev Choice := Nat → Nat

def allowed (f : Formula) (x : Truth) (w : Choice) : Prop :=
  ∀ j, j≤f.clauses → w j≤f.vars → lit f (w j) j (x (w j))=true

def pieceTail (w : Choice) (i j : Nat) : List Node :=
  if w j=i then [A i j,C j,B i j] else [A i j,B i j]

def piece (w : Choice) (i j : Nat) : List Node :=
  if w j=i then [G i j,A i j,C j,B i j] else [G i j,A i j,B i j]

def body (w : Choice) (i : Nat) : Nat → List Node
  | 0 => []
  | k+1 => body w i k ++ piece w i k

def core (f : Formula) (w : Choice) (i : Nat) : List Node :=
  body w i (f.clauses+1) ++ [G i (f.clauses+1)]

def row (f : Formula) (x : Truth) (w : Choice) (i : Nat) : List Node :=
  if x i then L i :: (core f w i ++ [U i])
  else U i :: ((core f w i).reverse ++ [L i])

def through (f : Formula) (x : Truth) (w : Choice) : Nat → List Node
  | 0 => []
  | k+1 => through f x w k ++ (row f x w k ++ [K (k+1)])

def ordered (f : Formula) (x : Truth) (w : Choice) : List Node :=
  K 0 :: through f x w (f.vars+1)

def oriented (f : Formula) (d : Bool) := if d then arc f else flipE (arc f)

variable {f : Formula} {x : Truth} {w : Choice} {i j : Nat}

theorem piece_track (h : allowed f x w) (hi : i≤f.vars) (hj : j≤f.clauses) :
    Track (oriented f (x i)) (G i j)
      (pieceTail w i j ++ [G i (j+1)]) (G i (j+1)) := by
  by_cases e : w j=i
  · have z := h j hj (by omega)
    rw [e] at z
    cases t : x i <;> rw [t] at z <;>
      simp [oriented,pieceTail,Track,e,flipE,arc,z]
  · cases x i <;> simp [oriented,pieceTail,Track,e,flipE,arc]

theorem body_track (h : allowed f x w) (hi : i≤f.vars) {k : Nat} (hk : k≤f.clauses+1) :
    bridge (oriented f (x i)) (L i) (body w i k) (G i k) := by
  induction k with
  | zero =>
    cases x i <;> simp [bridge,oriented,body,Track,arc,flipE]
  | succ k ih =>
    have left := ih (by omega)
    have right : bridge (oriented f (x i)) (G i k) (pieceTail w i k) (G i (k+1)) :=
      piece_track h hi (by omega)
    have e : piece w i k=G i k :: (pieceTail w i k) := by
      unfold piece pieceTail; split <;> rfl
    rw [body,e]
    exact left.cat right

theorem core_track (h : allowed f x w) (hi : i≤f.vars) :
    bridge (oriented f (x i)) (L i) (core f w i) (U i) := by
  have g := body_track h hi (Nat.le_refl _)
  apply g.last
  cases x i <;> simp [oriented,flipE,arc]

theorem row_track (h : allowed f x w) (hi : i≤f.vars) :
    bridge (arc f) (K i) (row f x w i) (K (i+1)) := by
  have g := core_track h hi
  cases e : x i with
  | true =>
    rw [e] at g
    rw [row,if_pos e]
    exact bridge.around (E:=arc f) g (by simp [arc]) (by simp [arc])
  | false =>
    rw [e] at g
    rw [row,if_neg (by simp [e])]
    exact bridge.around (E:=arc f) g.flip (by simp [arc]) (by simp [arc])

theorem through_track (h : allowed f x w) {k : Nat} (hk : k≤f.vars+1) :
    Track (arc f) (K 0) (through f x w k) (K k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).cat (row_track h (by omega))

def allTrue (_ : Nat) : Bool := true

def skipLast (f : Formula) (j : Nat) : Nat :=
  if j=f.clauses then f.vars+1 else f.vars

def fallback (f : Formula) : List Node :=
  ordered f allTrue (skipLast f) ++ [C f.clauses]

theorem allowed_default (f : Formula) : allowed f allTrue (skipLast f) := by
  intro j _ h
  by_cases e : j=f.clauses
  · subst j; simp [skipLast] at h; omega
  · simp [skipLast,e,lit,allTrue]

theorem choose_cover (sat : Sat f) :
    ∃ x w, allowed f x w ∧ ∀ j, j≤f.clauses → w j≤f.vars := by
  obtain ⟨x,s⟩ := add_slack sat
  have pick : ∀ j, ∃ i, j≤f.clauses → i≤f.vars ∧ lit f i j (x i)=true := by
    intro j
    by_cases h : j≤f.clauses
    · obtain ⟨i,z⟩ := s j h; exact ⟨i,fun _ => z⟩
    · exact ⟨0,fun u => False.elim (h u)⟩
  let w := fun j => Classical.choose (pick j)
  exact ⟨x,w,fun j hj _ => (Classical.choose_spec (pick j) hj).2,
    fun j hj => (Classical.choose_spec (pick j) hj).1⟩

#print axioms through_track
#print axioms allowed_default
end LoopLock.SAT
