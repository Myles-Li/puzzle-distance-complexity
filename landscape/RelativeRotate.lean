/-
SPDX-License-Identifier: MIT
在真正的行序目标盘上运行 A*、IDA* 及候选最优性检验。
直接量化标准盘的合法后继表，故旋转前后的后继排序无须相同。
-/
import RelativeBoard
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt.Reversed
set_option maxHeartbeats 1200000
variable {n p k N A B K scale : Nat} {S : Puzzle n} {out : Fin N → Puzzle n}
  {H : Normal n → Nat} {G : Puzzle n → Nat}
attribute [local instance] Belt.eqPuzzle

def renamed (n : Nat) (G : Puzzle n → Nat) : Normal n → Nat := fun v => G (restore n v)

theorem renamed_eval (n : Nat) (G : Puzzle n → Nat) (x : Puzzle n) :
    renamed n G (rotate n x) = G x := by unfold renamed; rw [restore_rotate]

theorem renamed_cap (cap : Relative.Cap (RealEdge n) (start n) n K scale G) :
    Relative.Cap (RealEdge n) (rowGoal n) n K scale (renamed n G) := by
  intro x d p
  have w := restore_walk p
  rw [restore_goal] at w
  exact cap _ d w

theorem renamed_top (n K : Nat) :
    renamed n (Relative.top (RealEdge n) (start n) n K) =
      Relative.top (RealEdge n) (rowGoal n) n K := by
  funext x
  have same : (fun k => Walk (RealEdge n) (restore n x) k (start n)) =
      (fun k => Walk (RealEdge n) x k (rowGoal n)) := by
    funext k
    apply propext
    have e := (transport (a:=restore n x) (k:=k)).symm
    rwa [rotate_restore] at e
  unfold renamed Relative.top Relative.distance
  rw [same]

theorem normal_low (p : Nat) (k : Nat)
    (path : Walk (RealEdge n) (rotate n S) k (rowGoal n)) : debt n p S ≤ k :=
  lower p k (transport.mp path)

theorem rotated_unique (inj : ∀ i j, out i=out j → i=j) :
    ∀ i j, rotate n (out i) = rotate n (out j) → i=j :=
  fun i j e => inj i j (rotate_inj n _ _ e)

theorem Witness.standard_paths (paths : Witness n p A B S out) :
    ∀ i, ∃ g h, Walk (RealEdge n) (rotate n S) g (rotate n (out i)) ∧
      Walk (RealEdge n) (rotate n (out i)) h (rowGoal n) ∧
      g+h ≤ debt n p S + A*(n*n) ∧ n*n*n ≤ B*h := by
  intro i
  obtain ⟨g,h,a,b,small,long⟩ := paths.reverse i
  exact ⟨g,h,rotate_walk a,transport.mpr b,small,long⟩

theorem Witness.filled (paths : Witness n p A B S out) (large : (A+1)*B≤n)
    (nb : 0<B) (many : 0<N) :
    Filled n (rotate n S) ∧ Filled n (rowGoal n) ∧ ∀ i, Filled n (rotate n (out i)) := by
  have hn := Relative.pos_n large nb
  have full := start_filled hn
  have forward {v w : Puzzle n} {l : Nat} (hv : Filled n v) (path : Walk (RealEdge n) v l w) :
      Filled n w := by
    induction path with
    | root => exact hv
    | snoc _ e ih => exact advance ih e
  obtain ⟨_,_,a,b,_,_⟩ := paths ⟨0,many⟩
  refine ⟨rotate_full (forward (forward full a) b),goal_full hn,?_⟩
  intro i
  obtain ⟨_,_,w,_,_,_⟩ := paths i
  exact rotate_full (forward full w)

theorem standard (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n p A B S out)
    (positive : 0<scale)
    (cap : ∀ x k, Walk (RealEdge n) x k (rowGoal n) → n*H x ≤ scale*((n-(A+1)*B)*k))
    (next : Normal n → List (Normal n)) (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    EveryRun (RealEdge n) next H scale (rotate n S) (rowGoal n) prune N ∧
    (∃ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d) ∧
    (∀ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d →
      VerifyRuns next H scale (rotate n S) (rowGoal n) d prune N) :=
  Relative.all_semantics large nb many (normal_low p) (fun i => rotate n (out i))
    (rotated_unique inj) paths.standard_paths positive cap next enum prune

theorem standard_top (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n p A B S out)
    (next : Normal n → List (Normal n)) (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    let top := Relative.top (RealEdge n) (rowGoal n) n ((A+1)*B)
    EveryRun (RealEdge n) next top n (rotate n S) (rowGoal n) prune N ∧
    (∃ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d) ∧
    (∀ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d →
      VerifyRuns next top n (rotate n S) (rowGoal n) d prune N) :=
  Relative.top_semantics large nb many (normal_low p) (fun i => rotate n (out i))
    (rotated_unique inj) paths.standard_paths next enum prune

-- 对标准后继表的明确实例，同时保留可采纳性、全局一致性和精确误差恒等式。
theorem standard_concrete (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n p A B S out) :
    let K := (A+1)*B
    let top := Relative.top (RealEdge n) (rowGoal n) n K
    Filled n (rotate n S) ∧ Filled n (rowGoal n) ∧
    Admissible (RealEdge n) top n (rowGoal n) ∧ top (rowGoal n)=0 ∧
    (∀ x y, RealEdge n x y → top x ≤ top y + n) ∧
    (∀ x d, Exact (RealEdge n) x (rowGoal n) d → top x + K*d = n*d) ∧
    (∃ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d) ∧
    ∀ prune, EveryRun (RealEdge n) (adjacent n) top n (rotate n S) (rowGoal n) prune N ∧
      ∀ d, Exact (RealEdge n) (rotate n S) (rowGoal n) d →
        VerifyRuns (adjacent n) top n (rotate n S) (rowGoal n) d prune N := by
  have ok := paths.filled large nb many
  have solution := standard_top large nb many out inj paths _ (standard_edges n)
  refine ⟨ok.1,ok.2.1,Relative.top_admissible _ _ _ _,Relative.top_zero _ _ _ _,
    fun _ _ e => Relative.top_consistent (fun _ _ h => edge_rev h) _ _ _ e,?_,(solution true).2.1,
    fun prune => ⟨(solution prune).1,(solution prune).2.2⟩⟩
  intro x d opt
  rw [Relative.top_value opt,←Nat.add_mul,Nat.sub_add_cancel large]

#print axioms renamed_top
#print axioms standard
#print axioms standard_top
#print axioms standard_concrete
end Belt.Reversed
