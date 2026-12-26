-- 正向算法只访问实际出现的变量子句对。
import LoopSparseFormula
import LoopTrack
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

def allowed (f : Formula) (x : Truth) (w : Choice) : Prop :=
  ∀ j, j<f.clauses → w j<f.vars → f.has (w j) j (x (w j))=true

def pieceTail (f : Formula) (w : Choice) (i j : Nat) : List Node :=
  if w (site f i j)=i then [A i j,C (site f i j),B i j] else [A i j,B i j]

def piece (f : Formula) (w : Choice) (i j : Nat) : List Node :=
  if w (site f i j)=i then [G i j,A i j,C (site f i j),B i j] else [G i j,A i j,B i j]

def body (f : Formula) (w : Choice) (i : Nat) : Nat → List Node
  | 0 => []
  | k+1 => body f w i k ++ piece f w i k

def core (f : Formula) (w : Choice) (i : Nat) : List Node :=
  body f w i (span f i) ++ [G i (span f i)]

def row (f : Formula) (x : Truth) (w : Choice) (i : Nat) : List Node :=
  if x i then L i :: (core f w i ++ [U i])
  else U i :: ((core f w i).reverse ++ [L i])

def through (f : Formula) (x : Truth) (w : Choice) : Nat → List Node
  | 0 => []
  | k+1 => through f x w k ++ (row f x w k ++ [K (k+1)])

def ordered (f : Formula) (x : Truth) (w : Choice) : List Node :=
  K 0 :: through f x w f.vars

def oriented (f : Formula) (d : Bool) := if d then arc f else flipE (arc f)

variable {f : Formula} {x : Truth} {w : Choice} {i j : Nat}

theorem piece_track (h : allowed f x w) (hi : i<f.vars) (hj : j<span f i) :
    Track (oriented f (x i)) (G i j)
      (pieceTail f w i j ++ [G i (j+1)]) (G i (j+1)) := by
  by_cases e : w (site f i j)=i
  · have z := h _ (site_bound hj) (by omega)
    rw [e] at z
    cases t : x i <;> rw [t] at z <;>
      simp [oriented,pieceTail,Track,e,flipE,arc,z]
  · cases x i <;> simp [oriented,pieceTail,Track,e,flipE,arc]

theorem body_track (h : allowed f x w) (hi : i<f.vars) {k : Nat} (hk : k≤span f i) :
    bridge (oriented f (x i)) (L i) (body f w i k) (G i k) := by
  induction k with
  | zero =>
    cases x i <;> simp [bridge,oriented,body,Track,arc,flipE]
  | succ k ih =>
    have left := ih (by omega)
    have right : bridge (oriented f (x i)) (G i k) (pieceTail f w i k) (G i (k+1)) :=
      piece_track h hi (by omega)
    have e : piece f w i k=G i k :: (pieceTail f w i k) := by
      unfold piece pieceTail; split <;> rfl
    rw [body,e]
    exact left.cat right

theorem core_track (h : allowed f x w) (hi : i<f.vars) :
    bridge (oriented f (x i)) (L i) (core f w i) (U i) := by
  have g := body_track h hi (Nat.le_refl _)
  apply g.last
  cases x i <;> simp [oriented,flipE,arc]

theorem row_track (h : allowed f x w) (hi : i<f.vars) :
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

theorem through_track (h : allowed f x w) {k : Nat} (hk : k≤f.vars) :
    Track (arc f) (K 0) (through f x w k) (K k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).cat (row_track h (by omega))

theorem choose_cover (sat : Sat f) :
    ∃ x w, allowed f x w ∧ ∀ j, j<f.clauses → w j<f.vars := by
  obtain ⟨x,s⟩ := sat
  have pick : ∀ j, ∃ i, j<f.clauses → i<f.vars ∧ f.has i j (x i)=true := by
    intro j
    by_cases h : j<f.clauses
    · obtain ⟨i,z⟩ := s j h; exact ⟨i,fun _ => z⟩
    · exact ⟨0,fun u => False.elim (h u)⟩
  let w := fun j => Classical.choose (pick j)
  exact ⟨x,w,fun j hj _ => (Classical.choose_spec (pick j) hj).2,
    fun j hj => (Classical.choose_spec (pick j) hj).1⟩

#print axioms through_track
#print axioms choose_cover
end LoopLock.Sparse
