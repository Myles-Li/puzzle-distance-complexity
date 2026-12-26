-- 三文字公式到最大度 4 的简单无向图。边长线性对应所需的稀疏版本。
import LoopSparseDegree
import LoopProtect
import LoopCover
namespace LoopLock.Sparse
open LoopLock.SAT (Node Sat Raw RawSat Three name_bound)
open LoopLock.Network LoopLock.SAT.Node

def sequence (cs : Raw) : List Node :=
  fallback (protect cs) (defaultX cs) (defaultW cs) (2*cs.length)

def labelsV (cs : Raw) : List Int := nodes (expand (sequence cs))
def graphE (cs : Raw) : List Slot := compiled (sequence cs) (arc (protect cs))
def mSize (cs : Raw) : Nat := (labelsV cs).length

theorem enumeration (cs : Raw) : Enumeration (live (protect cs)) (sequence cs) :=
  fallback_enum (default_almost cs)

theorem graph_ok {cs : Raw} (h : Three cs) : Graph (labelsV cs) (graphE cs) 4 :=
  graph_four (enumeration cs) (protected_narrow h)

theorem sat_complete {cs : Raw} (sat : RawSat cs) :
    Hamiltonian (labelsV cs) (graphE cs) := by
  obtain ⟨x,w,a,e⟩ := choose_cover ((protected_iff cs).mpr sat)
  exact (through_track a (Nat.le_refl _)).hamilton (enumeration cs) (full_enum a e)

theorem hamilton_iff (cs : Raw) : Hamiltonian (labelsV cs) (graphE cs) ↔ RawSat cs :=
  ⟨fun h => (protected_iff cs).mp (sat_sound (enumeration cs) h),sat_complete⟩

theorem fallback_two (cs : Raw) : pieces (graphE cs) (labelsV cs)=2 := by
  have h := through_track (default_almost cs).good (Nat.le_refl _)
  have sub : ∀ i, i ∈ ordered (protect cs) (defaultX cs) (defaultW cs) → i ∈ sequence cs :=
    fun _ m => mem_cat.mpr (Or.inl m)
  have mem : C (2*cs.length) ∈ sequence cs := mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
  exact h.two sub mem (by simp [arc])

theorem vertex_pair (cs : Raw) : 2≤mSize cs := by
  have e := pieces_le (graphE cs) (labelsV cs)
  rw [fallback_two] at e
  exact e

theorem m_exact (cs : Raw) :
    (mSize cs : Int)=3*(3*slotsUsed (protect cs) (protect cs).vars+
      4*((protect cs).vars : Int)+((protect cs).clauses : Int)+1) := by
  rw [mSize,labelsV,nodes,List.length_map,expand_len,Int.ofNat_mul,full_count (enumeration cs)]
  rfl

theorem m_bound {cs : Raw} (h : Three cs) : mSize cs≤108*cs.length+45 := by
  have s := full_bound (enumeration cs) (protected_narrow h)
  have u := name_bound h
  simp only [protect,slack] at s
  rw [mSize,labelsV,nodes,List.length_map,expand_len]
  omega

theorem pc_iff {cs : Raw} (h : Three cs) : pc (labelsV cs) (graphE cs)=1 ↔ RawSat cs := by
  have a := vertex_pair cs
  unfold mSize at a
  rw [pc_hamilton (graph_ok h).points (by omega),hamilton_iff]

theorem pc_unsat {cs : Raw} (h : Three cs) : pc (labelsV cs) (graphE cs)=2 ↔ ¬RawSat cs := by
  have d := (graph_ok h).points
  have u := pc_le d (graphE cs) (pi:=labelsV cs) ⟨d,fun _ => Iff.rfl⟩
  rw [fallback_two] at u
  obtain ⟨pi,ord,e⟩ := pc_order d (graphE cs)
  have a := vertex_pair cs
  unfold mSize at a
  have p := pieces_pos (pi:=pi) (by rw [ord.len d]; omega) (graphE cs)
  rw [←pc_iff h]
  omega

#print axioms graph_ok
#print axioms fallback_two
#print axioms m_bound
#print axioms pc_iff
#print axioms pc_unsat
end LoopLock.Sparse
