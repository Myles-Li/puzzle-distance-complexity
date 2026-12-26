-- 从显式三文字子句表到标准单位步盘面和显式候选复原字。全链条入口。
import LoopDegree
import LoopCodec
namespace LoopLock.SAT
open LoopLock Network

def labelsV (cs : Raw) : List Int := vertices (parse cs)
def graphE (cs : Raw) : List Slot := links (parse cs)
def mSize (cs : Raw) : Nat := countG (parse cs)
def sideN (cs : Raw) : Int := side (labelsV cs) 5
def boardP (cs : Raw) : Board := graphBoard (sideN cs) (labelsV cs) (graphE cs) 5
def cutoff (cs : Raw) : Int := 13*(mSize cs : Int)+2
def candidate (cs : Raw) : Word :=
  undo (graphWord (sideN cs) (labelsV cs) (graphE cs) 5 (labelsV cs))

def boardData (cs : Raw) := writeBoard (sideN cs) (boardP cs)
def wordData (cs : Raw) := writeWord (sideN cs) (candidate cs)

theorem graph_ok {cs : Raw} (h : Three cs) :
    Graph (labelsV cs) (graphE cs) 5 := graph_five (parse_narrow h)

theorem board_ok {cs : Raw} (h : Three cs) : BoardPerm (sideN cs) (boardP cs) :=
  graph_perm (graph_ok h) (Int.le_refl _)

theorem board_reachable {cs : Raw} (h : Three cs) : Reachable (sideN cs) (boardP cs) :=
  graph_reachable (graph_ok h) (Int.le_refl _)

theorem vertices_size (cs : Raw) : (labelsV cs).length=mSize cs := vertex_count _

theorem n_exact (cs : Raw) : sideN cs=15*(mSize cs : Int)+1 := by
  rw [sideN,side,vertices_size]; omega

theorem threshold_iff {cs : Raw} (h : Three cs) :
    AtMost (sideN cs) (boardP cs) (cutoff cs) ↔ RawSat cs := by
  have e := hamilton_reduction (graph_ok h) (Int.le_refl _) (vertex_pos (parse cs))
  rw [vertices_size,show 3*((5 : Nat) : Int)-2=13 by decide] at e
  exact e.trans ((hamilton_iff _).trans (parse_sat _))

theorem candidate_legal {cs : Raw} (h : Three cs) :
    Legal (sideN cs) (candidate cs) ∧ Solves (sideN cs) (boardP cs) (candidate cs) ∧
    ((candidate cs).length : Int)=cutoff cs+2 := by
  have a := graph_solve (graph_ok h) (Int.le_refl _) (order_self (graph_ok h).points)
  refine ⟨a.1,a.2.1,?_⟩
  have e := a.2.2
  have two : pieces (graphE cs) (labelsV cs)=2 := fallback_two (parse cs)
  rw [two,vertices_size,charge_factor] at e
  unfold candidate sideN cutoff
  omega

theorem optimal_iff {cs : Raw} (h : Three cs) :
    Optimal (sideN cs) (boardP cs) (candidate cs) ↔ ¬RawSat cs := by
  have e := two_piece_optimal (graph_ok h) (Int.le_refl _) (order_self (graph_ok h).points)
    (fallback_two (parse cs))
  exact e.trans (not_congr ((hamilton_iff _).trans (parse_sat _)))

theorem distance_formula {cs : Raw} (h : Three cs) :
    ((distance (sideN cs) (boardP cs) (board_reachable h) : Int)=cutoff cs ↔ RawSat cs) ∧
    ((distance (sideN cs) (boardP cs) (board_reachable h) : Int)=cutoff cs+2 ↔ ¬RawSat cs) := by
  have e := graph_distance (graph_ok h) (Int.le_refl _)
  rw [vertices_size] at e
  have t : pc (labelsV cs) (graphE cs)=1 ↔ RawSat cs := (pc_iff _).trans (parse_sat _)
  have u : pc (labelsV cs) (graphE cs)=2 ↔ ¬RawSat cs :=
    (pc_unsat _).trans (not_congr (parse_sat _))
  rw [←u,←t]
  unfold cutoff boardP sideN
  omega

theorem bits_threshold_iff {cs : Raw} (h : Three cs) :
    AtMost (sideN cs) (readBoard (sideN cs) (boardData cs)) (cutoff cs) ↔ RawSat cs := by
  rw [boardData,read_atMost (board_ok h),threshold_iff h]

theorem bits_optimal_iff {cs : Raw} (h : Three cs) :
    Optimal (sideN cs) (readBoard (sideN cs) (boardData cs))
      (readWord (sideN cs) (candidate cs).length (wordData cs)) ↔ ¬RawSat cs := by
  rw [wordData,readWord_spec (candidate_legal h).1,boardData,
      read_optimal (board_ok h),optimal_iff h]

#print axioms threshold_iff
#print axioms candidate_legal
#print axioms distance_formula
#print axioms bits_optimal_iff
end LoopLock.SAT
