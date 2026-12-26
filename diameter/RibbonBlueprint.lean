-- SPDX-License-Identifier: MIT
-- 电路到实际有向三次图及其单纯整数正交图，连同原始编号的交换层计数。
import RibbonDiagram
namespace AIG.Frame
open Weave DirectedTRVB RibbonLayout
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

def job := Weave.task (formula d) (inputs is gs z) (AIG.constraints is gs)
    (anchor z) AIG.first

abbrev Assembly := Weave.Joined (job d is gs z)
    ((Bosboom.slots (AIG.constraints is gs)).seq.length + 4*(grid d is gs z).length)
    (grid d is gs z).length

def assembly : Assembly d is gs z :=
  Weave.compiled (formula d) (inputs is gs z) (AIG.constraints is gs)
    (anchor z) AIG.first (RibbonLayout.Frame.inhabitedPositive (cnf d))

theorem number : (job d is gs z).u.columns = AIG.ports is gs :=
  RibbonLayout.Frame.aigColumns d is gs z

theorem grid_count : (job d is gs z).cs.length = (grid d is gs z).length :=
  by simp only [job,Weave.task,Bridge.columns,List.length_map,grid]

theorem frame :
    (RibbonLayout.Frame.aig d is gs z).Valid (job d is gs z).u (job d is gs z).cs.length := by
  rw [grid_count]
  exact RibbonLayout.Frame.aigValid d is gs z

theorem whole :
    Scene.Valid (RibbonLayout.Frame.aig d is gs z) (job d is gs z).cs
      (job d is gs z).u.columns := by
  exact RibbonLayout.Frame.scene (frame d is gs z) (job d is gs z).schedule

def fromAssembly (b : Assembly d is gs z) : Blueprint d is gs z := by
  have g := b.valid (frame d is gs z)
    (RibbonLayout.Frame.aigAxes d is gs z).topOne
    (RibbonLayout.Frame.aigAxes d is gs z).botOne (whole d is gs z)
  rw [number,grid_count] at g
  exact ⟨b.q,b.diagram (RibbonLayout.Frame.aig d is gs z),g,b.orientation (frame d is gs z)⟩

def blueprint : Blueprint d is gs z :=
  fromAssembly d is gs z (assembly d is gs z)

theorem exact_plan :
    let q := (blueprint d is gs z).q
    let m := AIG.ports is gs
    let c := (grid d is gs z).length
    q.plan.ties = m + 4*c ∧ q.plan.columns = c := by
  let b := assembly d is gs z
  have h : (Bosboom.slots (AIG.constraints is gs)).seq.length = AIG.ports is gs :=
    number d is gs z
  exact ⟨b.ties.trans (congrArg (fun n => n + 4*(grid d is gs z).length) h),b.cols⟩

end AIG.Frame
#print axioms AIG.Frame.blueprint
#print axioms AIG.Frame.exact_plan

