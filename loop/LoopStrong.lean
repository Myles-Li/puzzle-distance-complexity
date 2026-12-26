-- 强承诺版本。候选所有真连续子词最优，整体最优当且仅当原式不可满足。
import LoopRotate
namespace LoopLock.Sharp
open LoopLock.SAT (Raw RawSat Three)
open LoopLock.Sparse (labelsV graphE mSize graph_ok vertex_pair m_bound pc_iff pc_unsat hamilton_iff)

def strongN (cs : Raw) : Int := side (labelsV cs) 5
def strongP (cs : Raw) := graphBoard (strongN cs) (labelsV cs) (graphE cs) 5
def strongK (cs : Raw) : Int := 13*(mSize cs : Int)+2
def strongWord (cs : Raw) : Word :=
  undo (boundWord (strongN cs) (labelsV cs) (graphE cs) 5
    (firstLabel cs) (innerLabels cs) (lastLabel cs))

theorem reserve {cs : Raw} (h : Three cs) : Graph (labelsV cs) (graphE cs) 5 := by
  have g := graph_ok h
  exact ⟨by decide,g.points,g.endpoints,g.simple,fun i hi => by
    have a := g.degree_bound i hi; omega⟩

theorem all_private {cs : Raw} (h : Three cs) {i : Int} (hi : i ∈ labelsV cs) :
    (i,i) ∈ slots (labelsV cs) (graphE cs) 5 := by
  have a := (graph_ok h).degree_bound i hi
  exact private_mem hi (by omega)

theorem rotated_certificate (cs : Raw) :
    Order (labelsV cs) (firstLabel cs::(innerLabels cs++[lastLabel cs])) ∧
    pieces (graphE cs) (firstLabel cs::(innerLabels cs++[lastLabel cs]))=2 := by
  rw [←rotated_labels]
  exact ⟨rotated_order cs,rotated_two cs⟩

theorem proper_subwords {cs : Raw} (h : Three cs) : ProperGeodesic (strongN cs) (strongWord cs) := by
  obtain ⟨ord,two⟩ := rotated_certificate cs
  have a := (ord.members _).mp (List.mem_cons_self _ _)
  have z := (ord.members _).mp (List.mem_cons.mpr (Or.inr
    (mem_cat.mpr (Or.inr (List.mem_cons_self _ _)))))
  exact bound_proper (reserve h) (Int.le_refl _) (vertex_pair cs) ord two
    (all_private h a) (all_private h z) (first_non cs) (last_non cs)

theorem strong_candidate {cs : Raw} (h : Three cs) :
    Legal (strongN cs) (strongWord cs) ∧ Solves (strongN cs) (strongP cs) (strongWord cs) ∧
    ((strongWord cs).length : Int)=strongK cs+2 := by
  obtain ⟨ord,two⟩ := rotated_certificate cs
  have b := bound_spec (reserve h) (Int.le_refl _) ord
  refine ⟨b.1.undo_legal,b.2.1.solve,?_⟩
  rw [strongWord,undo_len,bound_size]
  have e := (graph_lift (reserve h) (Int.le_refl _) ord).2.2
  rw [two,charge_factor] at e
  unfold strongN strongK mSize
  omega

theorem strong_reachable {cs : Raw} (h : Three cs) : Reachable (strongN cs) (strongP cs) :=
  graph_reachable (reserve h) (Int.le_refl _)

theorem strong_distance {cs : Raw} (h : Three cs) :
    ((distance (strongN cs) (strongP cs) (strong_reachable h) : Int)=strongK cs ↔ RawSat cs) ∧
    ((distance (strongN cs) (strongP cs) (strong_reachable h) : Int)=strongK cs+2 ↔ ¬RawSat cs) := by
  have e := graph_distance (reserve h) (Int.le_refl _)
  rw [←pc_unsat h,←pc_iff h]
  unfold strongK strongP strongN mSize
  omega

theorem strong_threshold {cs : Raw} (h : Three cs) :
    AtMost (strongN cs) (strongP cs) (strongK cs) ↔ RawSat cs := by
  have m := vertex_pair cs
  unfold mSize at m
  exact (hamilton_reduction (reserve h) (Int.le_refl _) (by omega)).trans (hamilton_iff _)

theorem strong_optimal {cs : Raw} (h : Three cs) :
    Optimal (strongN cs) (strongP cs) (strongWord cs) ↔ ¬RawSat cs := by
  have c := strong_candidate h
  constructor
  · intro opt sat
    obtain ⟨w,l,s,a⟩ := (strong_threshold h).mpr sat
    have m := opt.2.2 w l s
    omega
  · intro unsat
    refine ⟨c.1,c.2.1,?_⟩
    intro v l s
    have lo := graph_lower (reserve h) (Int.le_refl _) l s
    rw [(pc_unsat h).mpr unsat,charge_factor] at lo
    have e := c.2.2
    unfold strongK mSize at e
    omega

theorem strong_size {cs : Raw} (h : Three cs) :
    0≤strongK cs ∧ strongK cs+2<strongN cs ∧ strongN cs≤1620*(cs.length : Int)+676 := by
  have lb := vertex_pair cs
  have ub := m_bound h
  unfold strongN side strongK
  unfold mSize at *
  omega

#print axioms proper_subwords
#print axioms strong_candidate
#print axioms strong_distance
#print axioms strong_optimal
#print axioms strong_size
end LoopLock.Sharp
