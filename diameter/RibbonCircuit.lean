-- SPDX-License-Identifier: MIT
-- 令初始带号为“子句、位置”。上沿按变量分组，下沿顺子句枚举。
-- 同一份排程同时产生相邻交换框坐标和实际的 ArcNet.Plan，未把布线计划留给调用者。
import RibbonStage
import CircuitTree

namespace Ribbon
open ArcNet DirectedTRVB Bosboom
variable {X C : Type} [DecidableEq X] [DecidableEq C]

abbrev Port (C : Type) := C × Three

def part (F : Formula X C) (x : X) : List (Port C) → List (Port C)
  | [] => []
  | j::js => if F j.1 j.2 = x then j :: part F x js else part F x js

theorem part_iff (F : Formula X C) (x : X) (ls : List (Port C)) (z : Port C) :
    z ∈ part F x ls ↔ z ∈ ls ∧ F z.1 z.2 = x := by
  induction ls with
  | nil => simp [part]
  | cons j ls ih =>
    by_cases h : z = j
    · subst j
      by_cases eq : F z.1 z.2 = x <;> simp [part,eq,ih]
    · by_cases eq : F j.1 j.2 = x <;> simp [part,eq,h,ih]

theorem part_clean (F : Formula X C) (x : X) (ls : List (Port C)) (h : Apart ls) :
    Apart (part F x ls) := by
  induction ls with
  | nil => trivial
  | cons j ls ih =>
    obtain ⟨nj,hc⟩ := h
    rw [part]
    split
    · exact ⟨fun hm => nj ((part_iff _ _ _ _).mp hm).1,ih hc⟩
    · exact ih hc

variable (F : Formula X C) (xs : Enum X) (cs : Enum C)

def top : Enum (Port C) where
  seq := gather (fun x => part F x (slots cs).seq) xs.seq
  every z := mem_gather.mpr ⟨F z.1 z.2,xs.every _,
    (part_iff _ _ _ _).mpr ⟨(slots cs).every _,rfl⟩⟩
  clean := apart_gather xs.clean (fun z => some (F z.1 z.2))
    (fun x => part_clean F x _ (slots cs).clean)
    (fun _ z h => congrArg some ((part_iff _ _ _ z).mp h).2)

def todo := (top F xs cs).seq.map (fun z => connection F z.1 z.2)

theorem table : ∀ x, x ∈ constraints F cs ↔ x ∈ todo F xs cs := by
  intro x
  constructor
  · intro h
    obtain ⟨j,_,row⟩ := mem_gather.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl | rfl
    · exact List.mem_map.mpr ⟨(j,.a),(top _ _ _).every _,rfl⟩
    · exact List.mem_map.mpr ⟨(j,.b),(top _ _ _).every _,rfl⟩
    · exact List.mem_map.mpr ⟨(j,.c),(top _ _ _).every _,rfl⟩
  · intro h
    obtain ⟨⟨j,i⟩,_,rfl⟩ := List.mem_map.mp h
    exact mem_gather.mpr ⟨j,cs.every _,by cases i <;> simp⟩

def script := (calculate (top F xs cs).seq (slots cs).seq).1
def grid := (calculate (top F xs cs).seq (slots cs).seq).2

theorem aligns :
    Align (top F xs cs).seq (slots cs).seq (script F xs cs) (grid F xs cs) :=
  correct _ _ (top F xs cs).clean (slots cs).clean (fun v =>
    ⟨fun _ => (slots cs).every v,fun _ => (top F xs cs).every v⟩)

theorem script_size :
    (script F xs cs).Valid ∧ (todo F xs cs).length = (script F xs cs).lines ∧
    (script F xs cs).lines = 3 * cs.seq.length ∧
    (script F xs cs).boxes = (grid F xs cs).length := by
  obtain ⟨a,b,c,d⟩ := (aligns F xs cs).sizes
  exact ⟨a,(List.length_map _ _).trans b,c.symm.trans (slots_len cs),d.symm⟩

def make (o : Order X C) :=
  install (base o) (constraints F cs) (todo F xs cs) (table F xs cs)
    (script F xs cs) (script_size F xs cs).1 (script_size F xs cs).2.1

theorem dimensions (o : Order X C) :
    let q := make F xs cs o
    let m := 3 * cs.seq.length
    let c := (grid F xs cs).length
    q.plan.ties = m + 4*c ∧ q.plan.columns = c ∧
    2*c + m ≤ m*m ∧
    (q.plan.vertices (vertices xs cs)).seq.length = xs.seq.length + 6*cs.seq.length +
      4*m + 20*c ∧
    (∀ z, z ∈ grid F xs cs → z.col + 2 ≤ m) := by
  obtain ⟨hv,len,lines,boxes⟩ := script_size F xs cs
  have done := installed (base o) (constraints F cs) (todo F xs cs)
    (table F xs cs) (script F xs cs) hv len
  rw [lines,boxes] at done
  have act := aligns F xs cs
  have start := act.sizes.2.1.trans lines
  have cost := act.bound
  rw [start] at cost
  have sz := (make F xs cs o).plan.size (vertices xs cs)
  rw [vertices_len] at sz
  let q := make F xs cs o
  have t : q.plan.ties = 3*cs.seq.length + 4*(grid F xs cs).length := done.1
  have c : q.plan.columns = (grid F xs cs).length := done.2
  refine ⟨t,c,cost,?_,fun z hz => ?_⟩
  · change (q.plan.vertices (vertices xs cs)).seq.length = _
    rw [Plan.size,vertices_len,t,c]
    omega
  · exact Nat.le_trans (act.moves.inside _ hz) (Nat.le_of_eq start)

theorem matching (o : Order X C) :
    Loopless (make F xs cs o).net :=
  (make F xs cs o).plan.simple (Bosboom.loopless o)

end Ribbon

namespace AIG
open DirectedTRVB
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    (d : Circuit I G) (is : Enum I) (gs : Enum G)

def braided := Ribbon.make (formula d) (signals is gs) (constraints is gs) (layout is gs)

def crossings := Ribbon.grid (formula d) (signals is gs) (constraints is gs)

def ports := 21 + 3*is.seq.length + 39*gs.seq.length

theorem braided_size :
    let q := braided d is gs
    let m := ports is gs
    let c := (crossings d is gs).length
    2*c + m ≤ m*m ∧ q.plan.ties = m + 4*c ∧ q.plan.columns = c ∧
    totalVertices q.plan = 52 + 8 * is.seq.length + 98 * gs.seq.length + 4*m + 20*c := by
  have eq : 3*(constraints is gs).seq.length = ports is gs := by
    rw [(sizes is gs).2,ports]
    omega
  obtain ⟨ties,cols,bound,_,_⟩ :=
    Ribbon.dimensions (formula d) (signals is gs) (constraints is gs) (layout is gs)
  rw [eq] at ties bound
  refine ⟨bound,ties,cols,?_⟩
  dsimp only [totalVertices,braided,crossings]
  rw [ties,cols]
  omega

#print axioms braided_size
end AIG

