-- SPDX-License-Identifier: MIT
-- 固定门头引线的精确格数。保底门的晚通道两端各缩短一格。
import MDMass
namespace MDGrid
open MDScene DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
set_option maxHeartbeats 600000

theorem Fan.middle_len (s : Fan) (p : Spot) (n : Nat) :
    (s.middle p n).length=n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => rw [middle,List.length_cons,ih]

theorem lead_len (i : Pin T C) (b : Bool) :
    (branch N i b).length=MDVisit.md (nose N i b) (xpos N i b,31)+1 := by
  have h := fan_ok N i b
  simp only [Fan.Good,fan] at h
  simp only [branch,stem,Fan.stem,Fan.middle_len,fan,List.length_cons,
    List.length_append,List.length_nil,MDVisit.md]
  omega

def leads (i : Pin T C) := (branch N i true).length+(branch N i false).length
def correction (t : T) := if t=N.guard then 2 else 0

theorem root_cost : leads N none = 79 := by
  rw [leads,lead_len,lead_len,root_x,root_x]; rfl

theorem tap_cost (t : T) :
    mass (leads N) (tapList t)+correction N t=338 := by
  simp only [tapList,mass.cons,mass.nil,leads,lead_len,tap_x,back_x]
  by_cases h : t=N.guard <;>
    simp [nose,mount,MDGrid.owner,localPort,MDVisit.Mount.atCell,MDVisit.md,correction,h] <;> omega

theorem clock_cost (c : C) : mass (leads N) (clkList c)=162 := by
  simp only [clkList,mass.cons,mass.nil,leads,lead_len,clock_x]
  simp [nose,mount,MDGrid.owner,localPort,MDVisit.Mount.atCell,MDVisit.md] <;> omega

theorem one_guard : mass (correction N) N.taps.seq=2 := by
  have n (l : List T) (h : N.guard ∉ l) : mass (correction N) l=0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have ne : i ≠ N.guard := fun e => h (List.mem_cons.mpr (.inl e.symm))
      rw [mass.cons,ih (fun m => h (List.mem_cons_of_mem _ m)),correction,if_neg ne]
  have u (l : List T) (a : Apart l) (h : N.guard∈l) : mass (correction N) l=2 := by
    induction l with
    | nil => contradiction
    | cons i l ih =>
      rw [mass.cons]
      by_cases eq : i=N.guard
      · subst i
        rw [n l a.1,correction,if_pos rfl]
      rw [correction,if_neg eq,ih a.2 ((List.mem_cons.mp h).resolve_left (Ne.symm eq))]
  exact u _ N.taps.clean (N.taps.every _)

theorem leads_cost :
    mass (leads N) (pins N).seq=338*N.taps.seq.length+162*N.clocks.seq.length+77 := by
  have tapSum := mass.same (tap_cost N) N.taps.seq
  rw [mass.add,mass.const,one_guard] at tapSum
  have clkSum := mass.same (clock_cost N) N.clocks.seq
  rw [mass.const] at clkSum
  change mass (leads N) (none::(gather tapList N.taps.seq ++ gather clkList N.clocks.seq))=_
  rw [mass.cons,root_cost,mass.join,mass.collect,mass.collect,clkSum]
  omega

def destinations : Enum (Pin T C) where
  seq := (pins N).seq.map N.wire
  every := fun i => List.mem_map.mpr ⟨N.reverse i,(pins N).every _,N.right i⟩
  clean := apartImg (pins N).clean (fun _ _ e => wire_inj N e)

def endsCost (i : Pin T C) := (branch N i true).length+(branch N (N.wire i) false).length

theorem ends_cost :
    mass (endsCost N) (pins N).seq=338*N.taps.seq.length+162*N.clocks.seq.length+77 := by
  have u := mass.eq (fun i => (branch N i false).length) (destinations N) (pins N)
  change mass _ ((pins N).seq.map N.wire)=_ at u
  rw [mass.map] at u
  rw [← leads_cost]
  unfold leads endsCost
  rw [mass.add,u,← mass.add]

end MDGrid
#print axioms MDGrid.ends_cost
