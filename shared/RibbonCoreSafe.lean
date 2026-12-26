-- SPDX-License-Identifier: MIT
-- 把线条的外包盒与去掉首尾的内包盒分开。不同线条的内部与其他整条线不相交。
import RibbonCore
namespace RibbonLayout.Core
open TileCharge

def dir (b : Bool) (x : Int) := if b then x else -x

-- 参数 0 表示闭包，1 表示仅含内部。转角外包盒只作必要条件使用。
def band (a : Arc) (x y h : Int) : Prop :=
  match a with
  | .stem k t => x = offset k ∧ 24+h ≤ dir t y ∧ dir t y ≤ 30-h
  | .turn k b t =>
    h ≤ dir b (x-offset k) ∧ dir b (x-offset k) ≤ 3 ∧
    18+h ≤ dir t y ∧ dir t y ≤ 24
  | .side k b t =>
    x = stripe k b ∧ offset (low t)+h ≤ y ∧ y ≤ offset (high t)-h
  | .cross k t =>
    y = offset t ∧ stripe (low k) true+h ≤ x ∧ x ≤ stripe (high k) false-h
  | .exit b t => y = offset t ∧ 21+h ≤ dir b x ∧ dir b x ≤ 30-h

variable {c p : Cell} {e f : Arc}

theorem enclosed (h : (route c e).Has p) : band e (p.1-c.1) (p.2-c.2) 0 := by
  have b := (nice c e).covers _ h
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    simp [band,first,last,point,xPort,yPort,region,between,dir,offset,
      low,high,rim,shift,stripe] at b ⊢
    omega

theorem strictly (h : (route c e).Interior p) : band e (p.1-c.1) (p.2-c.2) 1 := by
  obtain ⟨i,lo,hi,eq⟩ := h
  have n := nice c e
  have b := n.covers p ⟨i,Nat.le_of_lt hi,eq⟩
  have a : p ≠ first c e := by
    intro h
    have := n.simple.inj i 0 (Nat.le_of_lt hi) (Nat.zero_le _) (eq.trans (h.trans n.start.symm))
    omega
  have z : p ≠ last c e := by
    intro h
    have := n.simple.inj i _ (Nat.le_of_lt hi) (Nat.le_refl _) (eq.trans (h.trans n.finish.symm))
    omega
  obtain ⟨x,y⟩ := p
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    simp [band,first,last,point,xPort,yPort,region,between,dir,offset,
      low,high,rim,shift,stripe] at a z b ⊢
    omega

theorem fin_eq {n : Nat} (i j : Fin n) : i = j ↔ i.val = j.val :=
  ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

set_option maxHeartbeats 3000000 in
theorem unique_band {x y : Int} (a : band e x y 1) (b : band f x y 0) : e = f := by
  cases e
  case' stem k t => cases t
  case' turn k r t => cases r <;> cases t
  case' side k r i => cases r
  case' cross k t => skip
  case' exit r t => cases r
  all_goals
    cases f
    case' stem l u => cases u
    case' turn l s u => cases s <;> cases u
    case' side l s j => cases s
    case' cross l u => skip
    case' exit s u => cases s
  all_goals
    simp [band,dir,offset,low,high,rim,shift,stripe,fin_eq] at a b ⊢
    omega

theorem isolate (a : (route c e).Interior p) (b : (route c f).Has p) : e = f :=
  unique_band (strictly a) (enclosed b)

end RibbonLayout.Core

