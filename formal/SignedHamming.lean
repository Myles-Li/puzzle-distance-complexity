-- SPDX-License-Identifier: MIT
-- 在盘内逐格比对。每个不同的通用位恰好改变三格，任意其他位不受影响。
import SignedInterface
import LoopThreeCount
import TableWorst
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

open Choice Tables

theorem wideCode (h : G.Sound) (a : G.light) (d : ∀ i, G.dest i false≠G.dest i true)
    {f : (I → Bool) → Prop} (iffx : ∀ x, Hamiltonian G.vs (G.edges x) ↔ f x) :
    Code G.wideSide G.K f G.wideBoard := by
  obtain ⟨ρ,c,j⟩ := widePrepared h a d
  refine ⟨j.perm,j.tables,j.identifies,?_,?_⟩
  · exact fun x t => wideLow h a d x ((iffx x).mpr t)
  exact fun x t => wideHigh h a d x (mt (iffx x).mp t)

theorem pairCode (h : G.Sound) (a : G.light)
    {f : (I → Bool) → Prop} (iffx : ∀ x, Hamiltonian G.vs (G.edges x) ↔ f x) :
    Code G.side G.K f G.board := by
  obtain ⟨ρ,c,j⟩ := prepared h a
  refine ⟨j.perm,j.tables,j.identifies,?_,?_⟩
  · exact fun x t => low h a x ((iffx x).mpr t)
  exact fun x t => high h a x (mt (iffx x).mp t)

theorem wideHamming (h : G.Sound) (a : G.light) (d : ∀ i, G.dest i false≠G.dest i true)
    {A B : Board} (t : Table G.wideSide (G.wideBoard x) A)
    (u : Table G.wideSide (G.wideBoard y) B) :
    ThreeWay.differences G.wideSide A B=3*ThreeWay.ham G.ids x y := by
  obtain ⟨ρ,c,j⟩ := widePrepared h a d
  have uniq := ThreeWay.clean_ids (f:=G.pin) (distinct_cat.mp h.diff).2.1
  exact j.hamming uniq h.all t u

theorem wideEndpoints (h : G.Sound) (a : G.light) (d : ∀ i, G.dest i false≠G.dest i true)
    {A B : Board} (t : Table G.wideSide (G.wideBoard (off I)) A)
    (u : Table G.wideSide (G.wideBoard (on I)) B) :
    ThreeWay.differences G.wideSide A B=3*G.ids.length := by
  obtain ⟨ρ,c,j⟩ := widePrepared h a d
  have uniq := ThreeWay.clean_ids (f:=G.pin) (distinct_cat.mp h.diff).2.1
  exact j.endpoint_count uniq h.all t u

#print axioms wideCode
#print axioms wideHamming
#print axioms wideEndpoints
end LoopLock.Family.Net

