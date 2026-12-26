-- SPDX-License-Identifier: MIT
-- 逐阶段显示记录预算的精确表达式。
import MDTablePackage
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def tally (m w x : Nat) :=
  ((32*(m+1)+1)*m+1+32*(m+1)) +
  128*(m*m+m+1) +
  (4*(w*w)+16*x+5) +
  128*((m+1)*(m+1)+x+1) +
  ((1024*(3*w+m+2)+1)*m+1) +
  32*(x+m+(m+2*x)+1) +
  16*(m+1)

theorem header_time : (headers N).time =
    let m := (pins N).seq.length
    (32*(m+1)+1)*m+1+32*(m+1) := by
  dsimp only [headers]
  rw [Bill.each_uniform _ _ (32*((pins N).seq.length+1))]
  intros; rfl

theorem index_time :
    (directory N (width N) (allMarks N (headers N).val).val).time =
    4*(width N*width N)+16*(crossings N).seq.length+5 := by
  rw [marks_spec]
  simp only [directory,List.length_map]

theorem fitting_time (m : Nat) :
    (fixtures N m ((crossings N).seq.map (mark N))).time =
    128*((m+1)*(m+1)+(crossings N).seq.length+1) := by
  simp only [fixtures,List.length_map]

theorem pages_time (w m : Nat) (db : Directory N) :
    (pages N w m db (headers N).val).time =
    (1024*(3*w+m+2)+1)*(pins N).seq.length+1 := by
  rw [pages,Bill.each_uniform _ _ (1024*(3*w+m+2)),header_list,List.length_map]
  intros; rfl

theorem packing_time (ms : List (Mount N)) :
    (package N ((crossings N).seq.map (mark N))
      ((pins N).seq.map (ideal N)) ms).time =
      let m := (pins N).seq.length
      let x := (crossings N).seq.length
      32*(x+m+(m+2*x)+1) := by
  simp only [package,legs_eq,spec,List.length_map,departures_count]

theorem mark_time :
    (allMarks N (headers N).val).time =
    let m := (pins N).seq.length
    128*(m*m+m+1) := by
  simp only [allMarks,header_list,List.length_map]

theorem exact_time : (build N).time =
    tally (pins N).seq.length (width N) (crossings N).seq.length := by
  dsimp only [build]
  rw [header_time,mark_time,index_time,pages_time,filled,pages_eq,marks_spec,
    fitting_time,packing_time,header_list,List.length_map]
  rfl

end MDGrid.Tables
#print axioms MDGrid.Tables.exact_time
