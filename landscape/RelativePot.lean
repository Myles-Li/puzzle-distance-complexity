/-
SPDX-License-Identifier: MIT
由旧的三行带势函数得到反向求解的真实代价下界。
数据只需给从左上空的目标盘经过各标记点到共同初盘的路径。
不要求势函数等于目标距离，也不要求中间步单调。
-/
import RelativeSearch
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt.Reversed
set_option maxHeartbeats 1100000
variable {T : Type} {x y : Box T} {n p g k N A B scale : Nat}
  {S : Puzzle n} {H : Puzzle n → Nat}

theorem pot_step (d : Data T) (e : RealEdge n x y) : pot d y ≤ pot d x + 1 := by
  obtain ⟨ok,_,adj,move,i,hit⟩ := e
  have enter : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have same (j : T) (ne : j≠i) : level d x j=level d y j := by
    have away : x.1 j≠y.2 := fun eq => ne (ok.unique _ _ (eq.trans hit.symm))
    unfold level baseV mdH budgetH
    rw [move]
    simp [scatter,away]
  have balance := transfer (level d x) (level d y) d.tiles d.nodup i (d.full i) same
  have change : level d y i ≤ level d x i + 1 := by
    unfold level baseV mdH budgetH
    rw [enter,hit]
    unfold Adj at adj
    omega
  rw [pot_total,pot_total]
  omega

theorem pot_lip (d : Data T) (e : RealEdge n x y) :
    pot d y ≤ pot d x + 1 ∧ pot d x ≤ pot d y + 1 :=
  ⟨pot_step d e,pot_step d (edge_rev e)⟩

theorem pot_walk (d : Data T) (path : Walk (RealEdge n) x k y) : pot d y ≤ pot d x + k := by
  induction path with
  | root => exact Nat.le_refl _
  | snoc _ e ih => have := pot_step d e; omega

theorem reverse_path (path : Walk (RealEdge n) x k y) : Walk (RealEdge n) y k x := by
  induction path with
  | root => exact .root
  | snoc _ e ih => exact Walk.cons (edge_rev e) ih

def debt (n p : Nat) (S : Puzzle n) := pot (tileset n p) (start n) - pot (tileset n p) S

theorem lower (p : Nat) (k : Nat) (path : Walk (RealEdge n) S k (start n)) :
    debt n p S ≤ k := by
  have := pot_walk (tileset n p) path
  unfold debt
  omega

def Witness (n p A B : Nat) (S : Puzzle n) (out : Fin N → Puzzle n) :=
  ∀ i, ∃ g h, Walk (RealEdge n) (start n) h (out i) ∧ Walk (RealEdge n) (out i) g S ∧
    g+h + pot (tileset n p) S ≤ pot (tileset n p) (start n) + A*(n*n) ∧ n*n*n ≤ B*h

theorem Witness.reverse {out : Fin N → Puzzle n} (paths : Witness n p A B S out) :
    ∀ i, ∃ g h, Walk (RealEdge n) S g (out i) ∧ Walk (RealEdge n) (out i) h (start n) ∧
      g+h ≤ debt n p S + A*(n*n) ∧ n*n*n ≤ B*h := by
  intro i
  obtain ⟨g,h,a,b,short,long⟩ := paths i
  exact ⟨g,h,reverse_path b,reverse_path a,by unfold debt; omega,long⟩

theorem witness_of_common {out : Fin N → Puzzle n}
    (potCost : k + pot (tileset n p) S ≤ pot (tileset n p) (start n) + A*(n*n))
    (all : ∀ i, ∃ g h, Walk (RealEdge n) (start n) h (out i) ∧
      Walk (RealEdge n) (out i) g S ∧ g+h≤k ∧ n*n*n≤B*h) :
    Witness n p A B S out := by
  intro i
  obtain ⟨g,h,a,b,small,long⟩ := all i
  exact ⟨g,h,a,b,by omega,long⟩

attribute [local instance] Belt.eqPuzzle

theorem direct (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n p A B S out)
    (positive : 0<scale)
    (cap : ∀ x k, Walk (RealEdge n) x k (start n) → n*H x ≤ scale*((n-(A+1)*B)*k))
    (next : Puzzle n → List (Puzzle n)) (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    EveryRun (RealEdge n) next H scale S (start n) prune N ∧
    (∃ d, Exact (RealEdge n) S (start n) d) ∧
    (∀ d, Exact (RealEdge n) S (start n) d → VerifyRuns next H scale S (start n) d prune N) :=
  Relative.all_semantics large nb many (lower p) out inj paths.reverse positive cap next enum prune

theorem direct_top (large : (A+1)*B≤n) (nb : 0<B) (many : 0<N)
    (out : Fin N → Puzzle n) (inj : ∀ i j, out i=out j → i=j)
    (paths : Witness n p A B S out)
    (next : Puzzle n → List (Puzzle n)) (enum : Enumerates (RealEdge n) next) (prune : Bool) :
    let top := Relative.top (RealEdge n) (start n) n ((A+1)*B)
    EveryRun (RealEdge n) next top n S (start n) prune N ∧
    (∃ d, Exact (RealEdge n) S (start n) d) ∧
    (∀ d, Exact (RealEdge n) S (start n) d → VerifyRuns next top n S (start n) d prune N) :=
  Relative.top_semantics large nb many (lower p) out inj paths.reverse next enum prune

#print axioms pot_lip
#print axioms lower
#print axioms direct
#print axioms direct_top
end Belt.Reversed
