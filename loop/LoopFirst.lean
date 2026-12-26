-- 即使给出每个真连续子词都最优的候选，判定其首步是否能延伸成最短解仍等价于否定原式。
import LoopStrongPacked
namespace LoopLock.Sharp
open Step
open LoopLock.SAT (Raw RawSat Three)
open LoopLock.Sparse (labelsV graphE mSize vertex_pair)

def starts (n : Int) (P : Board) (s : Step) : Prop :=
  ∃ v, Optimal n P (s::v)

def first : Word → Step
  | [] => H 0 true
  | s::_ => s

def designated (cs : Raw) := first (strongWord cs)

theorem first_inversion (cs : Raw) (h : Three cs) :
    ∃ d, reverseStep (designated cs)=
      V (privateCol (slots (labelsV cs) (graphE cs) 5) (lastLabel cs)) d := by
  obtain ⟨ord,_⟩ := rotated_certificate cs
  have a := (ord.members _).mp (List.mem_cons_self _ _)
  have z := (ord.members _).mp (List.mem_cons.mpr (Or.inr
    (mem_cat.mpr (Or.inr (List.mem_cons_self _ _)))))
  obtain ⟨d,u,e⟩ := (promoted_ends (reserve h) (Int.le_refl _) ord
    (all_private h a) (all_private h z)).2
  refine ⟨d,?_⟩
  rw [designated,strongWord,strongN,e,undo_append]
  simp [undo,first,reverseStep]

theorem keep_first {cs : Raw} (h : Three cs) {v : Word}
    (legal : Legal (strongN cs) (designated cs::v))
    (done : Solves (strongN cs) (strongP cs) (designated cs::v)) :
    strongK cs+2 ≤ ((designated cs::v).length : Int) := by
  obtain ⟨d,e⟩ := first_inversion cs h
  have ord := (rotated_certificate cs).1
  have z := (ord.members _).mp (List.mem_cons.mpr (Or.inr
    (mem_cat.mpr (Or.inr (List.mem_cons_self _ _)))))
  have lo := forbidden_last (reserve h) (Int.le_refl _) (vertex_pair cs)
    (all_private h z) (last_non cs) legal.undo_legal (done.reach (board_ok h))
    (d:=d) (rest:=undo v) (by rw [undo,e])
  rw [undo_len,charge_factor] at lo
  unfold strongK mSize
  omega

theorem first_iff {cs : Raw} (h : Three cs) :
    starts (strongN cs) (strongP cs) (designated cs) ↔ ¬RawSat cs := by
  constructor
  · rintro ⟨v,opt⟩ sat
    have lo := keep_first h opt.1 opt.2.1
    obtain ⟨w,l,s,b⟩ := (strong_threshold h).mpr sat
    have u := opt.2.2 w l s
    omega
  · intro unsat
    have opt := (strong_optimal h).mpr unsat
    have len := (strong_candidate h).2.2
    have u := strong_size h
    rw [designated]
    cases e : strongWord cs with
    | nil => rw [e,List.length_nil] at len; omega
    | cons s w => rw [e] at opt; exact ⟨w,opt⟩

theorem packed_first {cs : Raw} (h : Three cs) :
    let z := SAT.unpack (pack cs)
    starts z.n z.position (first z.word) ↔ ¬RawSat cs := by
  rw [unpack_pack h]
  dsimp only
  simp only [starts,boardData,read_optimal (board_ok h)]
  exact first_iff h

#print axioms keep_first
#print axioms first_iff
#print axioms packed_first
end LoopLock.Sharp
