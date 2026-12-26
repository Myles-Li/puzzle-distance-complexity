-- SPDX-License-Identifier: MIT
-- 把角格预算球的半径同盘边长作显式比较。
import TileSAT
import TileRemote
namespace TileNet.Frame.Site
open AIG DirectedTRVB Physical PuzzleLogic TileCharge
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {ii : Enum I} {gg : Enum G} {z : I}
    (b : AIG.Frame.Blueprint d ii gg z)

def fee := 2551*DirectedTRVB.count (closedData b.q)+2901

theorem fee_lower : 5452≤fee b := by
  unfold fee DirectedTRVB.count
  omega

theorem width_expression :
    width b 0=1300*(fee b+100)*wide d ii gg z+17 := by
  change 20*(fee b+100)*(65*wide d ii gg z)+17=_
  rw [← Nat.mul_assoc _ 65, Nat.mul_right_comm 20 _ 65]

theorem range_small
    (ties : b.q.plan.ties=ports ii gg+4*(AIG.Frame.grid d ii gg z).length)
    (cols : b.q.plan.columns=(AIG.Frame.grid d ii gg z).length) :
    204*wide d ii gg z≤fee b := by
  have num := closedEq b.q
  rw [ties,cols] at num
  have scale : (AIG.Frame.side d ii gg z).toNat =
      500+100*ports ii gg+400*(AIG.Frame.grid d ii gg z).length := by
    unfold AIG.Frame.side RibbonLayout.frameBound RibbonLayout.H
    have p : 0 ≤ (500 + 100*(ports ii gg:Int) + 400*((AIG.Frame.grid d ii gg z).length:Int)) := by
      omega
    have r := Int.toNat_of_nonneg p
    omega
  unfold wide fee DirectedTRVB.count
  rw [scale]
  omega

theorem quadratic {a s : Nat} (positive : 5452≤a) (low : 204*s≤a) :
    1300*(a+100)*s+17≤7*(a*a) := by
  have p := Nat.mul_le_mul_left a low
  have q := Nat.mul_le_mul_left a positive
  rw [Nat.mul_left_comm a 204] at p
  rw [Nat.mul_comm a 5452] at q
  rw [Nat.mul_assoc 1300,Nat.add_mul a 100 s]
  omega

theorem width_fee
    (ties : b.q.plan.ties=ports ii gg+4*(AIG.Frame.grid d ii gg z).length)
    (cols : b.q.plan.columns=(AIG.Frame.grid d ii gg z).length) :
    width b 0≤7*(fee b*fee b) := by
  rw [width_expression]
  exact quadratic (fee_lower b) (range_small b ties cols)

variable {is : Enum (Option I)} {gs : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) is gs none) (l : Layers d)

theorem remote_label :
    let v := decision g l
    ∃ x, v.board x≠x ∧ fee g+3≤MD (emb v.blank) (emb x) := by
  letI := g.q.eq
  let pick : Fin 0 → I := Fin.elim0
  have one : Marked.Injective pick := fun {i} => Fin.elim0 i
  let h := paper g pick one Fin.elim0
  have st := h.placed.static (at_corner g 0)
  have pos : 0<h.kit.plan.t := Nat.zero_lt_succ _
  change ∃ x, transform (beginBoard g pick one Fin.elim0) x≠x ∧
    fee g+3≤MD (emb (turn (home g 0))) (emb x)
  have st' : RootStatic h.kit.plan (home g 0) (beginBoard g pick one Fin.elim0) := st
  have t := Separation.rotated_outside st' pos
  have e : h.kit.plan.allowance=fee g := rfl
  rw [e] at t
  exact t

#print axioms width_fee
#print axioms remote_label
end TileNet.Frame.Site
