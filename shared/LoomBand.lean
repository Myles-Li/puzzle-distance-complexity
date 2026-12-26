-- SPDX-License-Identifier: MIT
import BeltInstance
import LoomClock
/-!
一段路同时记录最小步数及允许损失。前半段将每条带的编码留在原处，
后半段回到该带，消掉编码造成的差异。两次都从第一列出发再回到第一列。
-/
open Belt ClearRows Parking OptimalSearch
namespace Loom
variable {T : Type}
def Zone (a : Int) (x : XY) := a-1≤x.1 ∧ x.1≤a+1 ∧ 1<x.2
instance (a : Int) (x : XY) : Decidable (Zone a x) := by unfold Zone; infer_instance

def PathCost (d : Data T) (x y : Box T) (lo loss : Nat) :=
  ∃ k, lo≤k ∧ Walk (RealEdge d.n) x k y ∧
    k+pot d y ≤ pot d x+loss ∧ Solid d.n y

structure Strip (d : Data T) (a : Int) (r : Nat) where
  before : Pick r → XY → XY
  after : XY → XY
  lock : ∀ c v, ¬Zone a v → before c v=v
  release : ∀ v, ¬Zone a v → after v=v
  keep : ∀ c v, Zone a v → Zone a (before c v)
  decode : ∀ c f, (∀ v, Zone a v → InBoard d.n v → before c v=before f v) →
    ∀ i, i<r → c.f i=f.f i
  forward : ∀ c x, Solid d.n x → x.2=(a,1) → Ready d a d.L d.R x →
    ∃ y, PathCost d x y (r*r) (8*d.n) ∧ y.2=(a,1) ∧ ∀ i, y.1 i=before c (x.1 i)
  back : ∀ c x y, Solid d.n x → x.2=(a,1) → Ready d a d.L d.R x →
    Solid d.n y → y.2=(a,1) →
    (∀ i, Zone a (x.1 i) → y.1 i=before c (x.1 i)) →
    (∀ i, ¬Zone a (x.1 i) → ¬Zone a (y.1 i)) →
    ∃ z, PathCost d y z 0 (8*d.n) ∧ z.2=(a,1) ∧
      ∀ i, z.1 i=if Zone a (x.1 i) then after (x.1 i) else y.1 i

def Supply (d : Data T) (r : Nat) := ∀ a, Range d a (d.n/64) → Strip d a r
end Loom

