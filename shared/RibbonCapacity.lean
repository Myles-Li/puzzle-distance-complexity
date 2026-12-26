-- SPDX-License-Identifier: MIT
-- 对照实际生成的电路布线，以端口数的三次多项式给出总长上界。
import RibbonBlueprint
import RibbonWidth
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace AIG.Frame
open Weave DirectedTRVB RibbonLayout RibbonLayout.Drawing RibbonLayout.Frame
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

theorem narrow_assembly (b : Assembly d is gs z) :
    (fromAssembly d is gs z b).map.Narrow (spanX (ports is gs)) := by
  rw [←number d is gs z]
  exact narrow_scene (aigAxes d is gs z) (grid d is gs z).length
    (pos:=b.pos) (arc:=b.arc) (cs:=(job d is gs z).cs)
    (job d is gs z).schedule b.pos_ok (b.used (frame d is gs z))

theorem narrow_blueprint :
    (blueprint d is gs z).map.Narrow (spanX (ports is gs)) :=
  narrow_assembly d is gs z (assembly d is gs z)

def heightCap (m : Nat) := 500+200*(m*m)
def areaCap (m : Nat) := spanX m * heightCap m

theorem thin_area :
    spanX (ports is gs) * (side d is gs z).toNat ≤ areaCap (ports is gs) := by
  apply Nat.mul_le_mul_left
  have sideBound := aigSide d is gs z
  rw [← Int.ofNat_mul] at sideBound
  have nonneg : 0≤side d is gs z := by
    unfold side frameBound H
    omega
  have cast := Int.toNat_of_nonneg nonneg
  unfold heightCap
  omega

theorem exact_names :
    (blueprint d is gs z).names.seq.length + 1 =
      52+8*is.seq.length+98*gs.seq.length+4*ports is gs+20*(grid d is gs z).length := by
  obtain ⟨ties,cols⟩ := exact_plan d is gs z
  letI := (blueprint d is gs z).q.eq
  simp only [Blueprint.names,Bosboom.labels,len_remove,ArcNet.Plan.size,
    Bosboom.vertices_len,inputs,Ribbon.prioritize_len,(AIG.sizes is gs).1,
    (AIG.sizes is gs).2]
  omega

theorem names_cap :
    (blueprint d is gs z).names.seq.length + 1 ≤ 10*(ports is gs * ports is gs) := by
  rw [exact_names]
  have h := aigCount d is gs z
  dsimp only at h
  have eq : ports is gs = 21+3*is.seq.length+39*gs.seq.length := rfl
  omega

theorem thin_total :
    let b := blueprint d is gs z
    let m := ports is gs
    totalLength b.map b.names + 1 ≤ areaCap m + 10*(m*m) := by
  dsimp only
  have h := (blueprint d is gs z).ok.narrow_packing
    (blueprint d is gs z).names (narrow_blueprint d is gs z)
  have area := thin_area d is gs z
  have names := names_cap d is gs z
  omega

end AIG.Frame
#print axioms AIG.Frame.narrow_blueprint
#print axioms AIG.Frame.exact_names
#print axioms AIG.Frame.names_cap
#print axioms AIG.Frame.thin_total
