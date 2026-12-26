-- SPDX-License-Identifier: MIT
import GridOrder
import Stockpile

/-!
固定一次制造所得的路径、线圈和所有端点，只修改每个桥块的逻辑输入位。
新输入重新验证全部装配条件，不对不同输入重复使用选择公理挑选路径。
-/
namespace Grid
open TileCharge Physical SwitchCost Upper.Forge
variable {m n j : Nat} {k : Kit} {w : Wires m} {z : Bits m} {u : Post}

def Post.reset (z : Bool) (u : Post) := {u with z := z}
def Kit.reset (f : Nat → Bool) (k : Kit) := {k with post := fun j => (k.post j).map (Post.reset (f j))}

variable (f : Nat → Bool)

theorem reset_none (tag : k.post j = none) : (k.reset f).post j = none := by
  simp [Kit.reset,tag]

theorem reset_some (tag : k.post j = some u) :
    (k.reset f).post j = some (u.reset (f j)) := by
  simp [Kit.reset,tag]

theorem reset_spec (h : Spec k n) : Spec (k.reset f) n := by
  refine ⟨?_,h.total,h.aligned,h.room,h.inside,h.allLegs,h.actual,h.elbowOnly,h.bent,
    h.joins,h.forks,h.plain,h.fibers,h.center,h.tails,?_⟩
  · exact ⟨h.frame.drawing,h.frame.bias,h.frame.distinct,h.frame.room⟩
  intro j u hit
  cases e : k.post j with
  | none => rw [reset_none f e] at hit; contradiction
  | some v =>
    rw [reset_some f e] at hit
    rw [← Option.some.inj hit]
    exact h.marks j v e

theorem reset_field (k : Kit) (j : Nat) (b : Bool) :
    Field (k.reset f) j b = Field k j b := by
  funext x
  apply propext
  unfold Field Enables Upper.Forge.Run front rear
  cases e : k.post j with
  | none => rw [reset_none f e]; rfl
  | some u => rw [reset_some f e]; rfl


def Wires.mask (w : Wires m) (k : Kit) (z : Bits m) (j : Nat) :=
  match w.tags z j with
  | some t => Coarse.label k.drawing j t.first t.bit
  | none => false

def Wires.retarget (w : Wires m) (k : Kit) (z : Bits m) := k.reset (w.mask k z)

theorem Marked.retarget (slots : Marked k (w.tags z)) (y : Bits m) :
    Marked (w.retarget k y) (w.tags y) := by
  constructor
  · funext j
    rw [Wires.retarget,Kit.reset]
    simp only [slots.code,signals]
    unfold Wires.mask Wires.tags
    cases Wires.locate j m w.pipe with
    | none => rfl
    | some i => rfl
  intro j t ht
  obtain ⟨i,rfl,rfl⟩ := (w.tags_iff _ _ _).mp ht
  exact slots.ends _ (w.select z i) (w.tags_pipe z i)

theorem Marked.bank (slots : Marked k (w.tags z)) (bank : Nat → Parts) :
    Marked {k with bank := bank} (w.tags z) := ⟨slots.code,slots.ends⟩

def toggle (t : Mark) (b : Bool) : Mark :=
  if b then ⟨t.lo,!t.fx,!t.fy,!t.rev⟩ else t

theorem rotate (w : Wires m) (k : Kit) (z : Bits m) (i : Fin m) :
    w.live z k i = toggle (w.live (fun _ => false) k i) (z i) := by
  unfold Wires.live Post.bridge Wires.signal Wires.select Tag.post
  simp only [Post.anchor,Coarse.label]
  cases z i <;> cases (k.drawing.fork (w.left i)).high (w.pipe i) <;>
    cases (Coarse.choose k.drawing (w.pipe i) (w.left i) (w.right i)).axis <;> rfl

#print axioms reset_field
#print axioms Marked.retarget
#print axioms rotate

end Grid
