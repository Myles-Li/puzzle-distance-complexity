-- SPDX-License-Identifier: MIT
-- 到整数网格的公开接口。q.net 与 map 严格共用同一套最终编号。
import RibbonRoot
import RibbonFrame
namespace AIG.Frame
open Bosboom DirectedTRVB RibbonLayout
variable {I G : Type} [DecidableEq I] [DecidableEq G]

def side (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :=
  frameBound (ports is gs) (grid d is gs z).length

structure Blueprint (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) where
  q : Done d is gs z
  map : RibbonLayout.Drawing (Nonroot q.mark (anchor z))
  valid : letI := q.eq; map.Valid (collapsed q.net q.mark (anchor z)) (side d is gs z)
  root : map.RootOrder

namespace Blueprint
variable {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    (b : Blueprint d is gs z)
def names := letI := b.q.eq; labels (inputs is gs z) b.q.plan (anchor z)
def graph := letI := b.q.eq; collapsed b.q.net b.q.mark (anchor z)
theorem ok : b.map.Valid b.graph (side d is gs z) := b.valid
end Blueprint
end AIG.Frame

