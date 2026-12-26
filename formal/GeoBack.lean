-- SPDX-License-Identifier: MIT
import GeoParts

/-! 先后对齐四次换行与一次空跑。坐标按总绕行圈数记，换行额外占一列。 -/
namespace Geo
set_option maxHeartbeats 1000000
variable {n q : Nat} {a : Int}

theorem sectionRun2 (fit : Fit n q a) :
    Block n q a (4+8*(q:Int)) (a+1) (a+3) (5+8*(q:Int))
      ((n:Int)-1-8*(q:Int)) (8*(q:Int)) (6+16*(q:Int)) ((n:Int)-1-16*(q:Int)) (16*(q:Int))
      (fun p => stage (a+1) a (132*(q:Int)) p (4*q)) := by
  have size := fit.size
  have two := fit.two
  have run := run_block fit (X:=(a+1)) (Y:=a) (h:=(4+8*(q:Int)))
    (u:=(5+8*(q:Int))) (w:=((n:Int)-1-8*(q:Int))) (t:=(8*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (4*q) (by constructor <;> omega)
    (fun p => marks q p (132*(q:Int))) (fun p i => marks_regular p i (by omega) (by omega))
  have left := run.coords (V:=(5+16*(q:Int))) (R:=((n:Int)-1-16*(q:Int))) (m:=(16*(q:Int)))
    (by omega) (by omega) (by omega)
  have turn := switch_block fit (X:=(a+1)) (Y:=(a+3)) (h:=(4+8*(q:Int)))
    (u:=(5+16*(q:Int))) (w:=((n:Int)-1-16*(q:Int))) (t:=(16*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by constructor <;> omega)
  exact (left.next turn (by omega)).coords (by omega) rfl rfl

theorem sectionRun3 (fit : Fit n q a) :
    Block n q a (4+8*(q:Int)) (a+3) (a+2) (6+16*(q:Int))
      ((n:Int)-1-16*(q:Int)) (16*(q:Int)) (7+24*(q:Int)) ((n:Int)-1-24*(q:Int)) (24*(q:Int))
      (fun p => stage (a+3) (a+2) (140*(q:Int)) p (4*q)) := by
  have size := fit.size
  have two := fit.two
  have run := run_block fit (X:=(a+3)) (Y:=(a+2)) (h:=(4+8*(q:Int)))
    (u:=(6+16*(q:Int))) (w:=((n:Int)-1-16*(q:Int))) (t:=(16*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (4*q) (by constructor <;> omega)
    (fun p => marks q p (140*(q:Int))) (fun p i => marks_regular p i (by omega) (by omega))
  have left := run.coords (V:=(6+24*(q:Int))) (R:=((n:Int)-1-24*(q:Int))) (m:=(24*(q:Int)))
    (by omega) (by omega) (by omega)
  have turn := switch_block fit (X:=(a+3)) (Y:=(a+2)) (h:=(4+8*(q:Int)))
    (u:=(6+24*(q:Int))) (w:=((n:Int)-1-24*(q:Int))) (t:=(24*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by constructor <;> omega)
  exact (left.next turn (by omega)).coords (by omega) rfl rfl

theorem sectionRun4 (fit : Fit n q a) :
    Block n q a (4+8*(q:Int)) (a+2) (a+1) (7+24*(q:Int))
      ((n:Int)-1-24*(q:Int)) (24*(q:Int)) (8+40*(q:Int)) ((n:Int)-1-40*(q:Int)) (40*(q:Int))
      (fun _ => plain (a+2) (a+1) (8*q)) := by
  have size := fit.size
  have two := fit.two
  have run := run_block fit (X:=(a+2)) (Y:=(a+1)) (h:=(4+8*(q:Int)))
    (u:=(7+24*(q:Int))) (w:=((n:Int)-1-24*(q:Int))) (t:=(24*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (8*q) (by constructor <;> omega)
    (fun _ _ _ => False) (fun _ _ => empty_regular q)
  have left := run.coords (V:=(7+40*(q:Int))) (R:=((n:Int)-1-40*(q:Int))) (m:=(40*(q:Int)))
    (by omega) (by omega) (by omega)
  have turn := switch_block fit (X:=(a+2)) (Y:=(a+1)) (h:=(4+8*(q:Int)))
    (u:=(7+40*(q:Int))) (w:=((n:Int)-1-40*(q:Int))) (t:=(40*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by constructor <;> omega)
  exact (left.next turn (by omega)).coords (by omega) rfl rfl

theorem sectionRun5 (fit : Fit n q a) :
    Block n q a (4+8*(q:Int)) (a+1) (a+5) (8+40*(q:Int))
      ((n:Int)-1-40*(q:Int)) (40*(q:Int)) (9+48*(q:Int)) ((n:Int)-1-48*(q:Int)) (48*(q:Int))
      (fun p => stage (a+1) (a+2) (124*(q:Int)) p (4*q)) := by
  have size := fit.size
  have two := fit.two
  have run := run_block fit (X:=(a+1)) (Y:=(a+2)) (h:=(4+8*(q:Int)))
    (u:=(8+40*(q:Int))) (w:=((n:Int)-1-40*(q:Int))) (t:=(40*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (4*q) (by constructor <;> omega)
    (fun p => marks q p (124*(q:Int))) (fun p i => marks_regular p i (by omega) (by omega))
  have left := run.coords (V:=(8+48*(q:Int))) (R:=((n:Int)-1-48*(q:Int))) (m:=(48*(q:Int)))
    (by omega) (by omega) (by omega)
  have turn := switch_block fit (X:=(a+1)) (Y:=(a+5)) (h:=(4+8*(q:Int)))
    (u:=(8+48*(q:Int))) (w:=((n:Int)-1-48*(q:Int))) (t:=(48*(q:Int)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by constructor <;> omega)
  exact (left.next turn (by omega)).coords (by omega) rfl rfl

theorem back_body (fit : Fit n q a) :
    Block n q a (4+8*(q:Int)) (a+1) (a+5) (5+8*(q:Int))
      ((n:Int)-1-8*(q:Int)) (8*(q:Int)) (9+48*(q:Int)) ((n:Int)-1-48*(q:Int))
      (48*(q:Int)) (stageTwo a) :=
  (((sectionRun2 fit).join (sectionRun3 fit) (by omega)).join (sectionRun4 fit) (by omega)).join (sectionRun5 fit) (by omega)

end Geo
