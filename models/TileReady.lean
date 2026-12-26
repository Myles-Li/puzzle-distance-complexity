-- SPDX-License-Identifier: MIT
-- 从整数网格布线的 Valid 与根口顺序，消去片阵层全部外部条件。
import SiteClosed
import TileAutomatic
import RibbonOutcome
namespace TileNet
open DirectedTRVB
variable {W : Type} [DecidableEq W] {u : Enum W} {d : Digraph W}
    {a : RibbonLayout.Drawing W} {s : Int}

theorem job_correct (u : Enum W) (h : a.Valid d s) (o : a.RootOrder) :
    let b := Tiles.Job.layout u h o
    Layout u d true b ∧ b.Verified ((2*s.toNat : Nat):Int) P Q ∧ b.Fibers P Q (rest u) := by
  obtain ⟨localOK,fib,real,covers⟩ := Tiles.Job.compile u h o
  have pos := h.vertices (none,false)
  have eq : ((2*s.toNat : Nat):Int) = 2*s := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg (show 0≤s by unfold RibbonLayout.InBox at pos; omega)]
    rfl
  refine ⟨⟨real,?_⟩,by rw [eq]; exact localOK,fib⟩
  intro j
  exact covers (fun _ => 0) _ ((real _).mpr ⟨j,rfl⟩)

theorem job_ready (x : Marking u m) (h : a.Valid d s) (o : a.RootOrder)
    (low : bias≤1) (seed : SwitchCost.Bits m) (bank : Nat → Grid.Parts) :
    Ready (x.kit d true bias seed (Tiles.Job.layout u h o) bank) (span u m (2*s.toNat))
      (x.wires.tags seed) := by
  obtain ⟨layout,localOK,fib⟩ := job_correct u h o
  exact x.build layout localOK fib low seed bank

namespace Frame
open AIG
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {c : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)}
    {f : ArcNet.Network B} {φ : Vertex (Option I) (Option G) → B}

theorem site_standard (l : Layers c) (p : AIG.Frame.Program (Guard.circuit c) is gs none f φ)
    {r : RibbonLayout.Drawing (Bosboom.Nonroot φ (AIG.Frame.anchor none))}
    (h : r.Valid (Diagram p) s) (o : r.RootOrder) :
    Small (span (AIG.Frame.data p) 0 (2*s.toNat)) (∃ x, eval l x=true) := by
  obtain ⟨layout,localOK,fib⟩ := job_correct (AIG.Frame.data p) h o
  exact standard_bare l p layout localOK fib

namespace Site
variable {d : Circuit I G} {ii : Enum I} {gg : Enum G} {z : I}
    (b : AIG.Frame.Blueprint d ii gg z)

def wide (d : Circuit I G) (ii : Enum I) (gg : Enum G) (z : I) :=
  2*(AIG.Frame.side d ii gg z).toNat
def map :=
  letI := b.q.eq
  Tiles.Job.layout b.names b.ok b.root

theorem blue : Blue b.q (map b) (wide d ii gg z) := by
  letI := b.q.eq
  exact job_correct b.names b.ok b.root

def width (m : Nat) := closedSpan b.q m (wide d ii gg z)

theorem ready (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m)
    (bank : Nat → Grid.Parts) (low : bias≤1) :
    letI := b.q.eq
    Ready (input b.q.plan pick one bias seed (map b) bank)
      (width b m) ((marks b.q.plan pick one).wires.tags seed) := by
  letI := b.q.eq
  exact assemble b.q.plan pick one seed bank (blue b).1 (blue b).2.1 (blue b).2.2 low

variable (l : Layers c) (g : AIG.Frame.Blueprint (Guard.circuit c) is gs none)

theorem bare : Bounded (width g 0) (∃ x, eval l x=true) :=
  close_guard l is gs g.q (blue g)

theorem signal (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m) :
    Bounded (width g m) (extendsSat l pick seed) :=
  close_signal l is gs g.q (blue g) pick one seed

end Site
#print axioms job_correct
#print axioms job_ready
#print axioms site_standard
#print axioms Site.blue
#print axioms Site.ready
#print axioms Site.bare
#print axioms Site.signal
end Frame
end TileNet
