-- SPDX-License-Identifier: MIT
-- 固定显式公式输出上的几何隔离。上界与下界同用一份盘面，没有外加绘图证书。
import TileRootScale
namespace TileNet.Separation
open Physical PuzzleLogic TileCharge
variable {n : Nat} {β p r : Pos n} {A B C : Board n} {w u : List (Pos n)}

theorem Mid.at_path (h : Mid β A w B p) : At β A w B p := by
  obtain ⟨s,t,_,_,eq,left,right⟩ := h
  exact ⟨s,t,eq,left,right⟩

def Remote (β : Pos n) (A : Board n) :=
  ∃ z, A z≠z ∧ n≤7*(MD (emb β) (emb z)*MD (emb β) (emb z))

def Insulated (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  ∃ z B, A z≠z ∧ n≤7*(MD (emb β) (emb z)*MD (emb β) (emb z)) ∧
    Mid β A w B z ∧
    ∀ u, (ordinary β).valid A u → u.length<w.length →
      (∀ p C, At β A u C p → Through β B z C p) ∧
      ∃ C, Mid β A u C z ∧ (∀ p D, At β A w D p → Through β D p C z) ∧
        ∀ path, Walk β B z path C z → 2*MD (emb β) (emb z)≤path.length

theorem isolate {H : Prop} (cert : Frame.Witness β A w H) (far : Remote β A) :
    Insulated β A w := by
  obtain ⟨z,wrong,big⟩ := far
  obtain ⟨B,l⟩ := mid_of_wrong ((move_iff cert.blank w).mp cert.solution) wrong
  refine ⟨z,B,wrong,big,l,?_⟩
  intro u good short
  obtain ⟨C,r⟩ := mid_of_wrong ((move_iff cert.blank u).mp good) wrong
  refine ⟨fun _ _ h => all_crossings cert good short l.at_path h,C,r,
    fun _ _ h => all_crossings cert good short h r.at_path,?_⟩
  intro path walk
  have le := ((barrier cert good short l r).2.2.2 path walk).2.2
  unfold MD at *
  omega

end TileNet.Separation

namespace TileNet.Frame.Site
open AIG DirectedTRVB Physical PuzzleLogic TileCharge Separation
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {is : Enum (Option I)} {gs : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) is gs none) (l : Layers d)

theorem remote_of (size : width g 0 ≤7*(fee g*fee g)) :
    let v := (deliver g l).restore
    Remote v.blank v.board := by
  unfold deliver
  rw [Instance.reload]
  obtain ⟨p,wrong,far⟩ := remote_label g l
  have dist : fee g≤MD (emb (decision g l).blank) (emb p) := by omega
  exact ⟨_,wrong,Nat.le_trans size (Nat.mul_le_mul_left 7 (Nat.mul_le_mul dist dist))⟩

end TileNet.Frame.Site
namespace TileNet.Formula
open AIG DirectedTRVB Physical PuzzleLogic TileCharge Separation TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

theorem remote : let r := (puzzle q).restore
    Remote r.blank r.board := by
  obtain ⟨ties,cols⟩ := AIG.Frame.exact_plan (Guard.circuit (chip q).net) (rows q) (columns q) none
  exact Site.remote_of (draw q) (chip q).schedule (Site.width_fee _ ties cols)

theorem isolated : let r := (puzzle q).restore
    Insulated r.blank r.board r.path :=
  isolate (guarantee q).1 (remote q)

#print axioms remote
#print axioms isolated
end TileNet.Formula

