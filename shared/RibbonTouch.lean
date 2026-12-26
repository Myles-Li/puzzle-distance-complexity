-- SPDX-License-Identifier: MIT
-- 每个闭交叉框只能在本桥自己的指定端点被碰到。
import RibbonSplit
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

def Touch (i : Nat) (cs : List Nat) (s : Port) (k : Fin 4) (h : Nat) (p : Cell) :=
  (∃ b, s=.box h b ∧ p=sourceAt i cs k s) ∨
  (∃ b, target cs s=.box h b ∧ p=targetAt i cs k (target cs s))

theorem touch_new (g : Schedule m (c::cs)) (hs : s.Valid m (c::cs).length)
    (hp : (localPath k i (c::cs) s).Has p) (box : core i c p) :
    Touch i (c::cs) s k 0 p := by
  have le : p.2<layerY (i+1) := by
    simp only [core,center,layerY,H] at box ⊢; omega
  obtain ⟨d,hd,rfl,hdp⟩ := early g hs hp le
  rcases Leg.hits_core hd hdp box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · right; exact ⟨true,target_gate _ _ true,by rw [owner,target_gate]; rfl⟩
  · right; exact ⟨false,target_gate _ _ false,by rw [owner,target_gate]; rfl⟩
  · left; exact ⟨true,rfl,rfl⟩
  · left; exact ⟨false,rfl,rfl⟩

theorem touch_lift (q : Touch (i+1) cs s k h p) (c : Nat) :
    Touch i (c::cs) (lift c s) k (h+1) p := by
  rcases q with ⟨b,rfl,eq⟩|⟨b,e,eq⟩
  · exact Or.inl ⟨b,rfl,by rw [sourceAt_box,eq]⟩
  right; rw [target_lift]
  exact ⟨b,by rw [e]; rfl,by rw [targetAt_up,eq]⟩

theorem local_core (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (localPath k i cs s).Has p) (hh : h<cs.length)
    (box : core (i+h) (col cs h) p) : Touch i cs s k h p := by
  induction cs generalizing s i h with
  | nil => simp [Nat.not_lt_zero] at hh
  | cons c cs ih =>
    cases h with
    | zero => exact touch_new g hs hp box
    | succ h =>
      have e : layerY (i+1)≤p.2 := by
        simp only [core,center,layerY,H] at box ⊢; omega
      obtain ⟨u,hu,rfl,q⟩ := late g hs hp e
      change core (i+(h+1)) (col cs h) p at box
      rw [show i+(h+1)=i+1+h by omega] at box
      exact touch_lift (ih g.tail hu q (Nat.lt_of_succ_lt_succ hh) box) c

theorem col_inside (g : Schedule m cs) (hh : h<cs.length) : col cs h+2≤m := by
  induction cs generalizing h with
  | nil => simp [Nat.not_lt_zero] at hh
  | cons c cs ih =>
    cases h with
    | zero => exact g.head
    | succ h => exact ih g.tail (Nat.lt_of_succ_lt_succ hh)

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.local_core
