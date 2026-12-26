-- SPDX-License-Identifier: MIT
import GridClosed
import RibbonCapacity

/-!
从接线程序的精确顶点数缩紧边长。令 t 为列数，棋盘边长的上界是
(m+1) 乘以 t 的四次多项式，m 是全称位数。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r : Nat}

def degreeFive (m r size : Nat) :=
  let t := 21+3*(m+r+1)+156*size
  let x := 500 + 100*t + 200*(t*t)
  4000000*((m+1)*(40*(t*t))*(2*x+1))

theorem tight_width (f : Statement m (Fin r)) :
    Site.width (draw f) m ≤ degreeFive m r f.size := by
  let t := 21+3*(m+r+1)+156*f.size
  let x := 500 + 100*t + 200*(t*t)
  let l := (rawLogic f).net
  let i := rawEnum m r
  let g := (rawLogic f).gates
  let a := AIG.ports i g
  have le : a ≤ t := by
    dsimp only [a,t,i,g]
    rw [AIG.ports,raw_size]
    have := (raw_cost f).1
    omega
  have sq := Nat.mul_le_mul le le
  have h := Site.fits l i g none
  have ht : Site.outerBound i g ≤ x := by
    change 500+100*a+200*(a*a) ≤ 500+100*t+200*(t*t)
    omega
  have height : Site.wide l i g none+1 ≤ 2*x+1 := by
    have bound := Nat.le_trans h ht
    unfold Site.wide
    omega
  have count := AIG.Frame.names_cap l i g none
  change (closedData (draw f).q).seq.length + 1 ≤ 10*(a*a) at count
  have gates : 4*(closedData (draw f).q).seq.length+2 ≤ 40*(t*t) := by omega
  exact Nat.le_trans (closedSpan_le (draw f).q m (Site.wide l i g none))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ gates) height))

#print axioms tight_width

theorem projection (f : Statement m (Fin r)) :
    ∃ p : Panel m, p.side ≤ degreeFive m r f.size ∧ Complete p ∧ p.Valid (Holds f) := by
  obtain ⟨p,len,h,valid⟩ := Braid.realized (draw f)
  exact ⟨p,by rw [len]; exact tight_width f,h,valid⟩

theorem unrestricted (f : Statement m (Fin r)) :
    ∃ (n : Nat) (β : Pos n) (K : Nat) (P Q : Board n),
      Corner β ∧ n ≤ degreeFive m r f.size ∧ K + 2*m ≤ 2*(n*n) ∧
      Number (Filled P Q) (2^m) ∧ Number (fun v => P v ≠ Q v) (3*m) ∧
      (∀ A, Filled P Q A → A β = β ∧ Within (ordinary β) A (704*n*(n*n)) ∧
        ∀ v, MD (emb (A v)) (emb v) ≤ 2) ∧
      (WorstLE (ordinary β) (Filled P Q) K ↔ ∀ z, ∃ x, Holds f z x) ∧
      (∀ t, Number (fun A => Filled P Q A ∧ Within (ordinary β) A K) t ↔
        Number (fun z => ∃ x, Holds f z x) t) := by
  obtain ⟨p,bound,h,valid⟩ := projection f
  exact ⟨p.side,p.blank,p.base,p.board (zeros m),p.board (ones m),p.corner,bound,
    h.small.1,h.cube.countAll,h.endpoints.1,h.endpoints.2,h.worst valid,h.count valid⟩

#print axioms projection
#print axioms unrestricted

end Grid
