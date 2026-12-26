-- SPDX-License-Identifier: MIT
import GridReset

/-!
输入位变化时复用同一个工厂的全部几何骨架。
所有证据都由该工厂原本的几何证据和开关域不变式推得。
-/
namespace Grid
open TileCharge Physical Upper.Forge Upper.Pipe
variable {k : Kit} {j : Nat} {i : Bool} {u : Post}
variable (f : Nat → Bool)

def retargetMain (t : Trunk k) : Trunk (k.reset f) where
  count := t.count
  shell := t.shell
  wire := t.wire
  scale := t.scale
  wound := t.wound
  built := by
    rw [reset_field]
    exact t.built

def retargetHead (t : Arm k i) : Arm (k.reset f) i where
  shell := t.shell
  wire := t.wire
  wound := t.wound
  built := by
    rw [reset_field]
    exact t.built

def retargetSwitch (t : SwitchBody k j u) :
    SwitchBody (k.reset f) j (u.reset (f j)) where
  shell := t.shell
  wire := t.wire
  built := by
    intro b
    rw [reset_field]
    exact t.built b
  wound := t.wound

def retargetRod : Rod k j → Rod (k.reset f) j
  | .empty h => .empty h
  | .ordinary h shell wire built wound =>
    .ordinary (reset_none f h) shell wire (by rw [reset_field]; exact built) wound
  | .marked _ h t => .marked _ (reset_some f h) (retargetSwitch f t)

def retargetFactory (a : Factory k) : Factory (k.reset f) :=
  ⟨retargetMain f a.center,fun i => retargetHead f (a.head i),
    fun j => retargetRod f (a.rod j)⟩

#print axioms retargetFactory
end Grid
