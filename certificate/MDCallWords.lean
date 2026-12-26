-- SPDX-License-Identifier: MIT
-- 以越过交叉器与读端口的精确物理坐标为字母。反向每个字母只需同一门内单射。
import MDCallWide
namespace MDCalls
open MDFlow MDScene MDVisit
variable {T C X : Type} [DecidableEq T] {ρ : T → Bool}
  {g : Node T C X} {cs ds : Calls T C X}
  {guard : T} {c d : Call T C X}

def coords (guard : T) (c : Call T C X) := (inPos guard c.1,outPos guard c.2)

def choices (guard : T) (ρ : T → Bool) : Node T C X → List Word
  | .inl t => callsOf (decide (t=guard)) (ρ t)
  | .inr (.inl _) => [clockWord]
  | .inr (.inr _) => crossWords

theorem physical_table (guard : T) (ρ : T → Bool) (g : Node T C X) :
    choices guard ρ g = (patterns ρ g).map (fun xs => (build ρ xs).map (coords guard)) := by
  rcases g with (t|c|x)
  · cases eq : ρ t <;>
      simp [choices,patterns,eq,callsOf,build,pair,booked,returned,wideOut,out,coords,inPos,outPos]
  · rfl
  rfl

def From (g : Node T C X) (cs : Calls T C X) := ∀ c∈cs, node c.1=g ∧ node c.2=g

theorem same_calls (left : From g cs) (right : From g ds)
    (eq : cs.map (coords guard)=ds.map (coords guard)) : cs=ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have a := left c (by simp)
      have b := right d (by simp)
      obtain ⟨head,tail⟩ := List.cons.inj eq
      have m := Prod.mk.inj head
      have same := Prod.ext (inPos_inj (a.1.trans b.1.symm) m.1)
        (outPos_inj (a.2.trans b.2.symm) m.2)
      rw [same,ih (fun u h => left u (List.mem_cons_of_mem _ h))
        (fun u h => right u (List.mem_cons_of_mem _ h)) tail]

theorem patterns_from {xs : List (Mark T C X)} (mem : xs∈patterns ρ g) : From g (build ρ xs) := by
  intro a hit
  obtain ⟨pre,eq⟩ := mem_build.mp hit
  rw [eq,node_wideOut]
  exact ⟨(listed mem).mp pre,(listed mem).mp pre⟩

variable [DecidableEq C] [DecidableEq X]

theorem project_from (ok : Matched cs) (g : Node T C X) : From g (project g cs) := by
  intro c hit
  obtain ⟨mem,eq⟩ := mem_project.mp hit
  exact ⟨eq,(ok c mem).symm.trans eq⟩

theorem words_iff (same : Matched cs) :
    rawWord guard g cs ∈ choices guard ρ g ↔ Script ρ g cs := by
  rw [physical_table,List.mem_map]
  constructor
  · rintro ⟨xs,mem,eq⟩
    exact ⟨xs,mem,same_calls (project_from same _) (patterns_from mem) eq.symm⟩
  rintro ⟨xs,mem,eq⟩
  exact ⟨xs,mem,by rw [rawWord,eq];rfl⟩

-- 判定晚通道是否进入 OC，直接从一次扫描得到当地模式。无需选择公理。
def read (guard : T) (cs : Calls T C X) (t : T) : Bool :=
  decide ((tapIn (decide (t=guard)) true,callOut)∈rawWord guard (.inl t) cs)

theorem read_cell {u b : Bool} {q : Word} (mem : q∈callsOf u b) :
    decide ((tapIn u true,callOut)∈q)=b := by
  simp [callsOf] at mem
  rcases mem with rfl|rfl|rfl <;> cases u <;> cases b <;> decide

theorem read_tap {t : T} {b : Bool}
    (mem : rawWord guard (.inl t) cs∈callsOf (decide (t=guard)) b) : read guard cs t=b :=
  read_cell mem

variable {w : Wire T C} {s : Split w X} {xs : List (Mark T C X)}

theorem complete (v : WideValid s ρ xs) (guard : T) (g : Node T C X) :
    rawWord guard g (build ρ xs)∈choices guard ρ g :=
  (words_iff (build_matched ρ xs)).mpr (scripted v g)

theorem read_back (v : WideValid s ρ xs) (guard : T) : read guard (build ρ xs)=ρ := by
  funext t
  exact read_tap (complete v guard (.inl t))

theorem realize (run : Run s.next none cs) (same : Matched cs)
    (tables : ∀ g,rawWord guard g cs∈choices guard ρ g) :
    WideValid s ρ (cs.map Prod.fst) ∧ cs=build ρ (cs.map Prod.fst) := by
  have scripts := fun g => (words_iff same).mp (tables g)
  exact ⟨from_script run scripts,unique_outputs scripts⟩

#print axioms physical_table
#print axioms words_iff
#print axioms read_cell
#print axioms read_back
#print axioms realize

-- MARKER
end MDCalls
