-- SPDX-License-Identifier: MIT
-- 从实际方片表执行无向粗格边判定。每一次判定只查局部轮廓与邻边端口。
import TileReady
import TileChartLookup
namespace TileNet
open Tiles DirectedTRVB TileCharge
variable {W : Type} [DecidableEq W] {u : Enum W} {d : Digraph W}
    {a : RibbonLayout.Drawing W} {s : Int} {x y : Cell} {j : Nat}

def readEdge (u : Enum W) (h : a.Valid d s) (o : a.RootOrder) : Cell → Cell → Nat → Bool :=
  let b := Job.layout u h o
  b.query (b.chartRead (Job.prepare u h o).picture.tile) P

theorem read_correct (h : a.Valid d s) (o : a.RootOrder) :
    readEdge u h o x y j=true ↔ ((Job.layout u h o).drawing P).At x y j := by
  have ok := (Job.compile u h o).1
  exact Map.chart_query ok (charts:=(Job.prepare u h o).picture.tile) (fun _ _ _ _ => Mosaic.touch)

namespace Frame.Site
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : AIG.Circuit I G}
    {ii : Enum I} {gg : Enum G} {z : I} (b : AIG.Frame.Blueprint d ii gg z)
def read :=
  letI := b.q.eq
  readEdge b.names b.ok b.root

theorem correct : read b x y j=true ↔ ((map b).drawing P).At x y j := by
  letI := b.q.eq
  exact read_correct b.ok b.root

#print axioms correct
end Frame.Site
end TileNet
