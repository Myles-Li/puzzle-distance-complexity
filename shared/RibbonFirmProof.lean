-- SPDX-License-Identifier: MIT
-- 匹配弧在两个方向都唯一，且其所有交换框下标处于实际框数以内。
import RibbonFirmLane
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout RibbonLayout.Bridge
variable {X C : Type} {u : FrameSpec X C} {cs : List Nat}
  {p q r s : Tip C} {k l : Lane} {a b : Bool} {x y z : Spot X C}

def framePrev (u : FrameSpec X C) : Bosboom.Node X C → Bosboom.Node X C
  | .main v => .main (u.order.prev v)
  | .aux j t => .aux j (Bosboom.succ t)

theorem frame_inverse (u : FrameSpec X C) (n : Bosboom.Node X C) :
    framePrev u (frameNext u n)=n := by
  cases n <;> simp [framePrev,frameNext,Bosboom.next_prev,u.order.left]

theorem Firm.view (f : Firm u cs x y) :
    (∃ n, x=.base n ∧ y=.base (frameNext u n)) ∨
    ∃ p q k, Strand u cs p q ∧ x=matchB p q k ∧ y=matchA p q k := by
  cases f with
  | frame n => exact Or.inl ⟨n,rfl,rfl⟩
  | through w k => exact Or.inr ⟨_,_,k,.outer w,rfl,rfl⟩
  | inside h j k => exact Or.inr ⟨_,_,k,.inner h j,rfl,rfl⟩

theorem Firm.live (schedule : Schedule u.columns cs) (f : Firm u cs x y) :
    active cs.length x ∧ active cs.length y := by
  rcases f.view with ⟨n,rfl,rfl⟩|⟨p,q,k,fa,rfl,rfl⟩
  · exact ⟨True.intro,True.intro⟩
  obtain ⟨a,b⟩ := fa.live schedule
  cases d : down k
  · simp only [matchA,matchB,d,Bool.false_eq_true,if_false]
    exact ⟨tip_live b _ _,tip_live a _ _⟩
  simp only [matchA,matchB,d,if_true]
  exact ⟨tip_live a _ _,tip_live b _ _⟩

theorem Firm.forward (top : OneColumn u.topColumn) (bot : OneColumn u.botColumn)
    (schedule : Schedule u.columns cs) (f : Firm u cs x y) (g : Firm u cs x z) : y=z := by
  rcases f.view with ⟨n,rfl,rfl⟩|⟨p,q,k,fa,rfl,rfl⟩ <;>
    rcases g.view with ⟨w,e,rfl⟩|⟨r,s,l,ga,e,rfl⟩
  · rw [Spot.base.inj e]
  · exact False.elim (base_ne_B _ _ _ _ e)
  · exact False.elim (base_ne_B _ _ _ _ e.symm)
  obtain ⟨rfl,rfl,rfl⟩ := fa.identifyB top bot schedule ga e
  rfl

theorem Firm.backward (top : OneColumn u.topColumn) (bot : OneColumn u.botColumn)
    (schedule : Schedule u.columns cs) (f : Firm u cs x z) (g : Firm u cs y z) : x=y := by
  rcases f.view with ⟨n,rfl,rfl⟩|⟨p,q,k,fa,rfl,rfl⟩ <;>
    rcases g.view with ⟨w,rfl,e⟩|⟨r,s,l,ga,rfl,e⟩
  · have h := congrArg (framePrev u) (Spot.base.inj e)
    rw [frame_inverse,frame_inverse] at h
    rw [h]
  · exact False.elim (base_ne_A _ _ _ _ e)
  · exact False.elim (base_ne_A _ _ _ _ e.symm)
  obtain ⟨rfl,rfl,rfl⟩ := fa.identifyA top bot schedule ga e
  rfl

end Weave
#print axioms Weave.Firm.live
#print axioms Weave.Firm.forward
#print axioms Weave.Firm.backward
