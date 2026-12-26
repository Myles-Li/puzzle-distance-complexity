-- SPDX-License-Identifier: MIT
-- 外框与印刷步骤的尺寸换算。无探针情形中，全部普通管都沿整条粗格边铺满。
import TileMark
namespace TileNet.Frame.Site
open TileCharge DirectedTRVB AIG Physical PuzzleLogic
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum I} {gg : Enum G} {z : I} (b : AIG.Frame.Blueprint d ii gg z)

def stride : Int := 20*((fee b+100 : Nat):Int)

theorem width_stride (pos : 0≤AIG.Frame.side d ii gg z) :
    (width b 0 : Int)=stride b*(130*AIG.Frame.side d ii gg z)+17 := by
  change ((20*(fee b+100)*(65*(2*(AIG.Frame.side d ii gg z).toNat))+17:Nat):Int)=_
  rw [Int.ofNat_add,Int.ofNat_mul,Int.ofNat_mul,Int.ofNat_mul 65,Int.ofNat_mul 2,
    Int.toNat_of_nonneg pos,← Int.mul_assoc (65:Nat) (2:Nat)]
  rfl

theorem rate {s L f n p : Int} (size : n=L*(130*s)+17)
    (side : 7100≤s) (pos : 2000≤L) (atFork : 130*(s-70)+2≤p)
    (toBox : L*(p-1)≤f+2) :
    n≤f+9100*L ∧ 99*n≤100*f := by
  have sf := Int.mul_le_mul_of_nonneg_left (show 130*s-9099≤p-1 by omega) (by omega : 0≤L)
  have ratio := Int.mul_le_mul_of_nonneg_left (show 923000≤130*s by omega) (by omega : 0≤L)
  rw [Int.mul_sub,Int.mul_comm L 9099] at sf
  rw [Int.mul_comm L 923000] at ratio
  omega

theorem far_start (pick : Fin 0 → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits 0)
    (w : Bosboom.Nonroot b.q.mark (AIG.Frame.anchor z))
    (sum : let p := b.map.loc (some w,true); p.1+p.2+70=AIG.Frame.side d ii gg z)
    (side : 7100≤AIG.Frame.side d ii gg z) :
    ∃ x, start b pick one seed (Nat.le_refl 1) x≠x ∧
      (width b 0 : Int) ≤ (MD (emb (home b 0)) (emb x) : Int) + 9100*stride b ∧
      99*width b 0 ≤ 100*MD (emb (home b 0)) (emb x) := by
  letI := b.q.eq
  obtain ⟨v,real,loc⟩ := Distant.doubled b.names b.ok b.root w sum
  let a := factory b pick one seed (Nat.le_refl 1)
  let r := raw b pick one seed 1
  have h := checks b pick one seed (Nat.le_refl 1)
  have empty : ∀ j, r.post j = none := by intro j; rfl
  have L : r.size.L=stride b := rfl
  obtain ⟨x,wrong,dist⟩ := Distant.displaced a h.1 h.2.1 empty real (at_corner b 0)
  have h1 : 2000≤stride b := by unfold stride; omega
  have h2 : 130*(AIG.Frame.side d ii gg z-70)+2≤
      (r.drawing.fork v).pos.1+(r.drawing.fork v).pos.2 := loc
  rw [L] at dist
  have h3 := rate (width_stride b (by omega)) side h1 h2 dist
  exact ⟨x,wrong,h3.1,by omega⟩

#print axioms width_stride
#print axioms rate
#print axioms far_start
end TileNet.Frame.Site


