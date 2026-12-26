-- SPDX-License-Identifier: MIT
-- 将显式公式直接接到无假设的格点布线；给出保底、见证与投影的可执行接口。
import MDFRecover
import MDRawGrid
namespace MDFlow.Input.Grid
open MDScene
variable (cs : Raw)

abbrev crossings := MDGrid.Crossing (net cs)
abbrev port := Mark (T cs) (C cs) (crossings cs)
def grid := MDGrid.layout (net cs)
def split := MDGrid.split (net cs)
def count := (MDGrid.crossings (net cs)).seq.length
def rescue := wideTrace (split cs)
def play (v : Int → Bool) : List (port cs) :=
  widen (split cs) (controls cs v) (run cs v)

theorem fit : Ready (grid cs) := MDGrid.ready _
theorem size :
    (grid cs).n=1088*cs.join.length+408*cs.length+1755 := MDGrid.raw_size cs

theorem width_budget : 49*width cs+89≤(grid cs).n := by
  have w := (exact_size cs).2.2
  rw [names,List.length_map] at w
  rw [size]
  omega

theorem channels : count cs+width cs ≤ width cs*width cs := by
  have h := MDGrid.cross_count (net cs)
  rw [MDGrid.pins_len] at h
  exact h

theorem fallback : WideValid (split cs) (modes cs) (rescue cs) ∧ modes cs (net cs).guard=true :=
  wide_backup _

theorem lengths {ρ : T cs → Bool} {xs : List (port cs)}
    (h : WideValid (split cs) ρ xs) :
    xs.length+1=width cs+2*count cs ∧
    xs.length+width cs+1≤2*(width cs*width cs) := by
  have d := wide_length (N:=net cs) h (MDGrid.crossings (net cs))
  change xs.length=3*taps cs+2*clocks cs+2*count cs at d
  have o : xs.length+1=width cs+2*count cs := by unfold width;omega
  exact ⟨o,by have t := channels cs;omega⟩

theorem tight (h : Three cs) : WidePossible (split cs) (net cs).guard false ↔ Sat cs :=
  wide_equivalent _ h

theorem forward (h : Three cs) {v : Int → Bool} (a : Holds cs v) :
    WideValid (split cs) (controls cs v) (play cs v) ∧ controls cs v (net cs).guard=false :=
  ⟨(solution h a).1.widen _,(solution h a).2⟩

theorem backward {ρ : T cs → Bool} {xs : List (port cs)}
    (e : WideValid (split cs) ρ xs) (g : ρ (net cs).guard=false) :
    Holds cs (read cs ρ) := recover (cs:=cs) (WideValid.erase (N:=net cs) e) g

theorem provision (h : Three cs) :
    Ready (grid cs) ∧ (grid cs).n≤3672*cs.length+1755 ∧
    (WidePossible (split cs) (net cs).guard false ↔ Sat cs) ∧
    WideValid (split cs) (modes cs) (rescue cs) ∧ modes cs (net cs).guard=true ∧
    (rescue cs).length+1=width cs+2*count cs ∧
    (rescue cs).length+width cs+1≤2*(width cs*width cs) ∧
    width cs≤74*cs.length+34 :=
  ⟨fit cs,(MDGrid.raw_bounds cs h).2.1,tight cs h,(fallback cs).1,(fallback cs).2,
   (lengths cs (fallback cs).1).1,(lengths cs (fallback cs).1).2,(linear h).2.2⟩

#print axioms forward
#print axioms backward
#print axioms provision
end MDFlow.Input.Grid
