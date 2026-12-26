-- 标准单位步的线性边长版本。M 为无向图点数，n=12M+1，候选长 10M+4。
import LoopLinearGraph
import LoopCodec
namespace LoopLock.Sparse
open LoopLock.SAT (Raw RawSat Three)

def sideN (cs : Raw) : Int := side (labelsV cs) 4
def boardP (cs : Raw) : Board := graphBoard (sideN cs) (labelsV cs) (graphE cs) 4
def cutoff (cs : Raw) : Int := 10*(mSize cs : Int)+2
def candidate (cs : Raw) : Word :=
  undo (graphWord (sideN cs) (labelsV cs) (graphE cs) 4 (labelsV cs))

def boardData (cs : Raw) := writeBoard (sideN cs) (boardP cs)
def wordData (cs : Raw) := writeWord (sideN cs) (candidate cs)

theorem board_ok {cs : Raw} (h : Three cs) : BoardPerm (sideN cs) (boardP cs) :=
  graph_perm (graph_ok h) (Int.le_refl _)

theorem board_reachable {cs : Raw} (h : Three cs) : Reachable (sideN cs) (boardP cs) :=
  graph_reachable (graph_ok h) (Int.le_refl _)

theorem n_exact (cs : Raw) : sideN cs=12*(mSize cs : Int)+1 := by
  rw [sideN,side,mSize]; omega

theorem threshold_iff {cs : Raw} (h : Three cs) :
    AtMost (sideN cs) (boardP cs) (cutoff cs) ↔ RawSat cs := by
  have m := vertex_pair cs
  unfold mSize at m
  exact (hamilton_reduction (graph_ok h) (Int.le_refl _) (by omega)).trans (hamilton_iff _)

theorem candidate_legal {cs : Raw} (h : Three cs) :
    Legal (sideN cs) (candidate cs) ∧ Solves (sideN cs) (boardP cs) (candidate cs) ∧
    ((candidate cs).length : Int)=cutoff cs+2 := by
  have a := graph_solve (graph_ok h) (Int.le_refl _) (order_self (graph_ok h).points)
  refine ⟨a.1,a.2.1,?_⟩
  have e := a.2.2
  rw [fallback_two,charge_factor] at e
  unfold candidate sideN cutoff mSize
  omega

theorem optimal_iff {cs : Raw} (h : Three cs) :
    Optimal (sideN cs) (boardP cs) (candidate cs) ↔ ¬RawSat cs := by
  have e := two_piece_optimal (graph_ok h) (Int.le_refl _) (order_self (graph_ok h).points)
    (fallback_two cs)
  exact e.trans (not_congr (hamilton_iff cs))

theorem distance_formula {cs : Raw} (h : Three cs) :
    ((distance (sideN cs) (boardP cs) (board_reachable h) : Int)=cutoff cs ↔ RawSat cs) ∧
    ((distance (sideN cs) (boardP cs) (board_reachable h) : Int)=cutoff cs+2 ↔ ¬RawSat cs) := by
  have e := graph_distance (graph_ok h) (Int.le_refl _)
  rw [←pc_unsat h,←pc_iff h]
  unfold cutoff boardP sideN mSize
  omega

theorem bits_threshold_iff {cs : Raw} (h : Three cs) :
    AtMost (sideN cs) (readBoard (sideN cs) (boardData cs)) (cutoff cs) ↔ RawSat cs := by
  rw [boardData,read_atMost (board_ok h),threshold_iff h]

theorem bits_optimal_iff {cs : Raw} (h : Three cs) :
    Optimal (sideN cs) (readBoard (sideN cs) (boardData cs))
      (readWord (sideN cs) (candidate cs).length (wordData cs)) ↔ ¬RawSat cs := by
  rw [wordData,readWord_spec (candidate_legal h).1,boardData,
      read_optimal (board_ok h),optimal_iff h]

theorem k_bound (cs : Raw) : 0≤cutoff cs ∧ cutoff cs+2<sideN cs := by
  have m := vertex_pair cs
  rw [cutoff,n_exact]; omega

theorem n_bound {cs : Raw} (h : Three cs) :
    0<sideN cs ∧ (sideN cs).toNat ≤ 1296*cs.length+541 := by
  have m := m_bound h
  have pos : 0<sideN cs := by have z := k_bound cs; omega
  have e := Int.toNat_of_nonneg (show 0≤sideN cs by omega)
  have t := n_exact cs
  omega

theorem word_bound {cs : Raw} (h : Three cs) :
    (candidate cs).length < (sideN cs).toNat := by
  have e := (candidate_legal h).2.2
  have z := k_bound cs
  have a := Int.toNat_of_nonneg (show 0≤sideN cs by omega)
  omega

#print axioms threshold_iff
#print axioms candidate_legal
#print axioms distance_formula
#print axioms bits_optimal_iff
#print axioms n_bound
end LoopLock.Sparse
