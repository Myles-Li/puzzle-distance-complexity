-- SPDX-License-Identifier: MIT
import GridMaterial

/-!
只需把已印出的桥位朝向取反，便可从全零模板得到全一模板。
因此制表时无需再按变量名搜索逻辑开关或对每个端点重跑制管。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost Upper.Forge
variable {n m j : Nat} {k : Kit} {w : Wires m} {β : Pos n} {u : Post}
variable {z : Bits m}

def flipBit (b p : Bool) := if b then !p else p

def opposite (z : Bits m) (b : Bool) : Bits m := fun j => flipBit b (z j)

theorem Marked.flip (h : Marked k (w.tags z)) (b : Bool) (tag : k.post j = some u) :
    w.mask k (opposite z b) j = flipBit b u.z := by
  rw [h.code,signals] at tag
  cases e : w.tags z j with
  | none => rw [e] at tag; contradiction
  | some t =>
    rw [e] at tag
    obtain ⟨i,rfl,rfl⟩ := (w.tags_iff z j t).mp e
    rw [← Option.some.inj tag,Wires.mask,w.tags_pipe]
    simp only [Wires.select,opposite,Tag.post,Coarse.label]
    cases b <;> cases z i <;> simp [flipBit]

namespace StaticPrint
open Upper Upper.Pipe Upper.Units

def rod (b : Bool) : Rod k j → Net
  | .empty _ => []
  | .ordinary _ _ wire _ _ => net wire
  | .marked u _ t =>
    let v := flipBit b u.z
    (retargetSwitch (fun _ => v) t).materials v

theorem rod_flip (h : Marked k (w.tags z)) (b : Bool) (r : Rod k j) :
    rod b r = (retargetRod (w.mask k (opposite z b)) r).sets none := by
  cases r with
  | empty => rfl
  | ordinary => rfl
  | marked u tag t =>
    simp only [rod,retargetRod,Rod.sets,involve,SwitchBody.materials,SwitchBody.body,
      retargetSwitch,Post.reset,Kit.reset,h.flip b tag]

def printBank (a : Factory k) (b : Bool) (j : Nat) : Net :=
  if j=k.P then net a.center.wire else
  if j=k.Q false then (a.head false).materials false else
  if j=k.Q true then (a.head true).materials false else
  rod b (a.rod j)

theorem printBank_eq (a : Family w k n) (b : Bool) (mem : j ∈ k.ids) :
    printBank a.factory b j = (a.forInput (opposite a.seed b)).bank none j := by
  simp only [printBank,Family.forInput,Factory.bank,retargetFactory,Wires.retarget,Kit.reset]
  split
  · rfl
  next ne =>
    split
    · rfl
    next nf =>
      split
      · rfl
      next nt =>
        have ok : j ∈ k.rest := by simpa [Kit.ids,ne,nf,nt] using mem
        rw [if_pos ok]
        exact rod_flip a.slots _ _

#print axioms Marked.flip
#print axioms rod_flip
#print axioms printBank_eq
end StaticPrint
end Grid
