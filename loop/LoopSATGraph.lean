-- 公式到普通简单无向图的汇总。图的点序直接取可计算的二段备选序。
import LoopSound
import LoopEnumeration
import LoopCover
namespace LoopLock.SAT
open LoopLock Network Node

def vertices (f : Formula) : List Int := nodes (expand (fallback f))
def links (f : Formula) : List Slot := compiled (fallback f) (arc f)
def countG (f : Formula) : Nat := 3*countD f
def defaultCap (f : Formula) : Nat := countG f+2

theorem vertex_count (f : Formula) : (vertices f).length=countG f := by
  rw [vertices,nodes,List.length_map,expand_len,fallback_len,countG]

theorem graph_all (f : Formula) : Graph (vertices f) (links f) (defaultCap f) := by
  have g := graph_full (fallback_enum f).expandEnum.diff (wire (arc f))
  rw [expand_len,fallback_len] at g
  exact g

theorem sat_complete {f : Formula} (sat : Sat f) : Hamiltonian (vertices f) (links f) := by
  obtain ⟨x,w,h,e⟩ := choose_cover sat
  exact (through_track h (Nat.le_refl _)).hamilton (fallback_enum f) (full_enum x e)

theorem hamilton_iff (f : Formula) : Hamiltonian (vertices f) (links f) ↔ Sat f :=
  ⟨sat_sound (fallback_enum f),sat_complete⟩

theorem fallback_two (f : Formula) : pieces (links f) (vertices f)=2 := by
  have h := through_track (allowed_default f) (Nat.le_refl _)
  have sub : ∀ i, i ∈ ordered f allTrue (skipLast f) → i ∈ fallback f :=
    fun _ m => mem_cat.mpr (Or.inl m)
  have mem : C f.clauses ∈ fallback f :=
    mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
  exact h.two sub mem (by simp [arc])

theorem vertex_pos (f : Formula) : 0 < (vertices f).length := by
  have e := pieces_le (links f) (vertices f)
  rw [fallback_two] at e
  omega

theorem pc_iff (f : Formula) : pc (vertices f) (links f)=1 ↔ Sat f := by
  rw [pc_hamilton (graph_all f).points (vertex_pos f),hamilton_iff]

theorem pc_unsat (f : Formula) : pc (vertices f) (links f)=2 ↔ ¬Sat f := by
  have d := (graph_all f).points
  have u := pc_le d (links f) (pi:=vertices f) ⟨d,fun _ => Iff.rfl⟩
  rw [fallback_two] at u
  obtain ⟨pi,ord,e⟩ := pc_order d (links f)
  have p := pieces_pos (pi:=pi) (by rw [ord.len d]; exact vertex_pos f) (links f)
  rw [←pc_iff]
  omega

#print axioms hamilton_iff
#print axioms fallback_two
#print axioms pc_unsat
end LoopLock.SAT
