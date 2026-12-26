-- SPDX-License-Identifier: MIT
-- 普通点保留整组标记行。每个通用位给一个度二选择点，选择其第二条边的端点。
import LoopTour
namespace LoopLock.Family

structure Net (I : Type) where
  base : List Int
  ids : List I
  pin : I → Int
  dest : I → Bool → Int
  core : List Slot

namespace Net
variable {I : Type} (G : Net I)

def pins := G.ids.map G.pin
def vs := G.base ++ G.pins
def link (x : I → Bool) (i : I) : Slot := (G.pin i,G.dest i (x i))
def edges (x : I → Bool) : List Slot := G.core ++ G.ids.map (G.link x)

structure Sound : Prop where
  all : ∀ i, i∈G.ids
  large : 2≤G.base.length
  target : ∀ i b, G.dest i b∈G.base
  graphs : ∀ x, Graph G.vs (G.edges x) 4
  core_pin : ∀ i, degree G.core (G.pin i)=1
  necessary : ∀ x pi, distinct pi → (∀ v, v∈pi → v∈G.vs) →
    (∀ v, v∈G.base → v∈pi) → path (G.edges x) pi → Order G.vs pi
  backup : ∀ x, ∃ pi, Order G.vs pi ∧ pieces (G.edges x) pi≤2

end Net
end LoopLock.Family

