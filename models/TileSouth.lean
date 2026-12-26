-- SPDX-License-Identifier: MIT
-- 最右端下沿的主圈入口仍是实际顶点，其坐标和恰小于外框预算 70。
import TileIsolation
namespace TileNet.Distant
open TileCharge DirectedTRVB RibbonLayout Bosboom Weave
variable {X C : Type} {u : FrameSpec X C} {j : Job X C} {t c : Nat}

theorem rightmost (a : Frame.Axes u) : ∃ z, u.botColumn z + 1=u.columns := by
  have step (k : Nat) (z : Ribbon.Port C) (h : u.columns≤u.botColumn z + k) :
      ∃ v, u.botColumn v + 1=u.columns := by
    induction k generalizing z with
    | zero =>
      have m := a.botLess z
      omega
    | succ k ih =>
      rcases a.lower z with ⟨x,_,_,e⟩|⟨v,_,e⟩
      · exact ⟨z,e⟩
      exact ih v (by omega)
  exact step u.columns (u.initial u.root) (Nat.le_add_left _ _)

theorem position (b : Joined j t c) (a : FrameDrawing X C) (z : Ribbon.Port C) :
    ∃ w, (b.diagram a).loc (some w,true)=a.loc (.segIn z) := by
  let v : Node X C := .main (.seg z.1 z.2)
  have e := (b.rem (b.q.mark v) v).mpr rfl
  have nonroot : b.q.mark v ≠ source b.q.mark j.u.root := by
    intro eq
    rw [eq] at e
    change b.fromA none=_ at e
    rw [b.rootA] at e
    simp [v] at e
  let w : b.W := ⟨b.q.mark v,nonroot⟩
  refine ⟨w,?_⟩
  change Scene.loc a j.cs (place true (b.map.src (b.q.mark v)))=_
  rw [e]
  rfl

variable {I G : Type} [DecidableEq I] [DecidableEq G] (d : AIG.Circuit I G)
    (ii : Enum I) (gg : Enum G) (z : I)

theorem south :
    let g := AIG.Frame.blueprint d ii gg z
    ∃ w, let p := g.map.loc (some w,true)
         p.1+p.2+70=AIG.Frame.side d ii gg z := by
  obtain ⟨k,last⟩ := rightmost (Frame.aigAxes d ii gg z)
  obtain ⟨w,e⟩ := position (AIG.Frame.assembly d ii gg z) (Frame.aig d ii gg z) k
  refine ⟨w,?_⟩
  change let p := ((AIG.Frame.assembly d ii gg z).diagram (Frame.aig d ii gg z)).loc (some w,true)
         p.1+p.2+70=AIG.Frame.side d ii gg z
  rw [e]
  rw [Frame.aigColumns] at last
  change (Frame.branchIn (u:=Frame.aigSpec d ii gg z) k)+yBottom (AIG.Frame.grid d ii gg z).length
    +70=AIG.Frame.side d ii gg z
  unfold Frame.branchIn Frame.R centerX yBottom AIG.Frame.side frameBound H
  omega

#print axioms rightmost
#print axioms position
#print axioms south
end TileNet.Distant



