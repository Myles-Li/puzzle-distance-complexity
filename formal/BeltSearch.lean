-- SPDX-License-Identifier: MIT
import BeltInstance
import AxisReady
import BothSearch
import BoardSearch

/-!
把三行带终点送入两种逐步定义的搜索程序。所有类型仍是有限盘上的实际滑步。
-/
open ClearRows OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Parking
namespace Belt

variable {n p b C scale D : Nat}
abbrev Puzzle (n : Nat) := Box (Tile n)
def cutoff (n p : Nat) := (16*initialMD n p+n*n+15)/16
def countBound (n p : Nat) := fact (n/64)^p

noncomputable def jointBound (n p b : Nat) (x : Puzzle n) :=
  joint (Y:=View) project (rule n) b (inversions n (labels n) (goal n p)) (n-1) x (goal n p)

def FitsBound (n p b scale : Nat) (H : Puzzle n → Nat) :=
  ∀ a l, Feasible (Y:=View) project (rule n) b (inversions n (labels n) (goal n p)) (n-1)
    a (goal n p) l → 32*H a ≤ scale*(32*jointBound n p b a+n*n)

theorem lower (h : Size n p) (k : Nat) (path : Walk (RealEdge n) (start n) k (goal n p)) :
    cutoff n p ≤ k := by
  have := true_cost h path
  unfold cutoff
  omega

theorem strict (h : Size n p) (pos : 0<p) (room : 1≤b ∧ 65536*b≤n)
    {H : Puzzle n → Nat} (positive : 0<scale) (allowed : FitsBound n p b scale H)
    (t : Nat) : ∃ g, Strict (RealEdge n) H scale (cutoff n p) (start n) g (last n p t) := by
  have r := run_bands h t
  obtain ⟨g,lt,run,pay⟩ := r.path
  have span := time_up h pos
  change g ≤ timeMax n p at lt
  change Walk (RealEdge n) (start n) g (last n p t) at run
  obtain ⟨a,b'⟩ := prefix_ready h run (by omega)
  have bound : 16*initialMD n p+n*n ≤ 16*cutoff n p := by unfold cutoff; omega
  have big := h.large
  have mul := h.mult
  rw [initial_value h] at pay

  refine ⟨g,endpoint_key n b ((n:Int)/2) (start n) _ (goal n p) r.solid.1
    (goal_ok h) (labels n) (labels_distinct n) labels_mem (labels_size (by omega))
    ⟨room.1,by omega,by omega⟩ (width h t) _ (n-1) a b'
    h.bands (cost_loss h pos) pay bound positive H allowed
    (support_inversions n (labels_distinct n) (goal n p)) run⟩


def indices : (N : Nat) → List (Fin N)
  | 0 => []
  | n+1 => ⟨0,by omega⟩ :: (indices n).map Fin.succ

theorem index_size (N : Nat) : (indices N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [indices,ih]

theorem index_fresh (N : Nat) : Distinct (indices N) := by
  induction N with
  | zero => exact True.intro
  | succ N ih =>
    rw [indices,Distinct]
    refine ⟨?_,map_distinct _ ?_ ih⟩
    · intro e
      obtain ⟨i,_,hi⟩ := List.mem_map.mp e
      have := congrArg Fin.val hi
      contradiction
    · intro i j e
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val e))

-- 明确统计两份程序实际记录的不同状态数。
def HardRuns {X : Type} [DecidableEq X] (E : X → X → Prop) (next : X → List X)
    (s t : X) (H : X → Nat) (scale D count : Nat) (prune : Bool) : Prop :=
    ∃ st u r a,
      AStar.run next H scale t (AStar.remaining next s D (AStar.init s)+1)
        (AStar.init s) = some (st,u) ∧
      IDAStar.run next H scale s t prune (scale*D+1) = some r ∧
      r.last=some a ∧
      IDAStar.trial next H scale s t prune a.threshold = .failed (some r.threshold) a.log ∧
      a.threshold<r.threshold ∧ r.threshold=scale*r.goal.g ∧
      Exact E s t u.g ∧ Exact E s t r.goal.g ∧
      count ≤ cardinal (st.history.map AStar.Node.x) ∧
      count ≤ cardinal (a.log.map IDAStar.Frame.x)

local instance stateEq (n : Nat) : DecidableEq (Puzzle n) :=
  decideBoard (labels n) labels_mem

def Searches (n p scale D : Nat) (H : Puzzle n → Nat) (prune : Bool) :=
  HardRuns (RealEdge n) (neighbors n (labels n)) (start n) (goal n p)
    H scale D (countBound n p) prune

theorem both_bound (h : Size n p) (pos : 0<p) (room : 1≤b ∧ 65536*b≤n)
    {H : Puzzle n → Nat} (positive : 0<scale) (allowed : FitsBound n p b scale H)
    (adm : Admissible (RealEdge n) H scale (goal n p))
    (sol : Walk (RealEdge n) (start n) D (goal n p)) (prune : Bool) :
    Searches n p scale D H prune := by
  let out : Fin (countBound n p) → Puzzle n := fun t => last n p t
  have short := strict h pos room positive allowed
  obtain ⟨_,path⟩ := short 0
  obtain ⟨st,u,r,a,runA,runI,fail,log,lt,atG,exactA,exactI,_,large⟩ :=
    both (enumerates n (labels n) labels_mem) adm positive sol (lower h) path.first prune out
      (many h) (fun i => short i)
  have pair := large (indices (countBound n p)) (index_fresh _)
  rw [index_size] at pair
  exact ⟨st,u,r,a,runA,runI,fail,log,lt,atG,exactA,exactI,pair⟩


noncomputable def library (n p : Nat) (groups : Puzzle n → List (Group (Tile n))) (x : Puzzle n) :=
  total ((groups x).map (projected (Y:=View) project (rule n) x (goal n p)))

theorem allocation_bound {groups : Puzzle n → List (Group (Tile n))}
    (alloc : ∀ v, Allocated (groups v) b scale) :
    FitsBound n p b scale (library n p groups) := by
  intro a k feasible
  have w : library n p groups a ≤ scale * jointBound n p b a :=
    weighted_joint feasible (groups a) (alloc a)
  have up := Nat.mul_le_mul_left 32 w
  rw [← Nat.mul_assoc, Nat.mul_comm 32 scale,Nat.mul_assoc] at up
  rw [Nat.mul_add scale]
  exact Nat.le_trans up (Nat.le_add_right _ _)

theorem patterns (h : Size n p) (pos : 0<p) (room : 1≤b ∧ 65536*b≤n)
    (positive : 0<scale) (groups : Puzzle n → List (Group (Tile n)))
    (alloc : ∀ v, Allocated (groups v) b scale)
    (sol : Walk (RealEdge n) (start n) D (goal n p)) (prune : Bool) :
    Searches n p scale D (library n p groups) prune :=
  both_bound h pos room positive (allocation_bound alloc)
    (projected_admissible _ _ _ _ _ alloc) sol prune

theorem top (h : Size n p) (pos : 0<p) (room : 1≤b ∧ 65536*b≤n)
    (sol : Walk (RealEdge n) (start n) D (goal n p)) (prune : Bool) :
    Searches n p 1 D (jointBound n p b) prune := by
  apply both_bound h pos room (by decide) _ (Q_admissible n b (labels_distinct n) (goal n p)) sol
  intro v k _
  rw [Nat.one_mul]
  exact Nat.le_add_right _ _

#print axioms strict
#print axioms both_bound
#print axioms patterns
#print axioms top
end Belt

