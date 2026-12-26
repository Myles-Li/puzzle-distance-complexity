-- SPDX-License-Identifier: MIT
-- 用逻辑地址解出四线的物理线号。A 与 B 两侧的方向位各自确定。
import RibbonFirmBand
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout RibbonLayout.Bridge
variable {X C : Type} {u : FrameSpec X C} {cs : List Nat}
  {p q r s : Tip C} {k l : Lane} {a b : Bool} {x y z : Spot X C}

def readLine (a : Bool) : Spot X C → Nat
  | .base _ => 0
  | .pivot _ k => k.val
  | .cap _ b d => (if b=d then 2 else 0)+(if b=a then 1 else 0)

theorem lane_cases (k : Lane) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
  have h := k.isLt
  rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 ∨ k.val=3 by omega) with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem lane_at (a : Bool) (p : Tip C) (k : Lane) :
    readLine (X:=X) a (tipAt p (a != down k) k)=k.val := by
  cases p <;> cases a <;> rcases lane_cases k with rfl|rfl|rfl|rfl <;> rfl

theorem read_B (p q : Tip C) (k : Lane) :
    readLine (X:=X) false (matchB p q k)=k.val := by
  cases e : down k
  · have h := lane_at (X:=X) false q k
    simpa [matchB,e] using h
  have h := lane_at (X:=X) false p k
  simpa [matchB,e] using h

theorem read_A (p q : Tip C) (k : Lane) :
    readLine (X:=X) true (matchA p q k)=k.val := by
  cases e : down k
  · have h := lane_at (X:=X) true p k
    simpa [matchA,e] using h
  have h := lane_at (X:=X) true q k
  simpa [matchA,e] using h

theorem tip_inj (e : tipAt (X:=X) p b k=tipAt q b k) : p=q := by
  cases p <;> cases q <;> simp [tipAt] at e ⊢ <;> exact e

theorem tip_live {n : Nat} (h : openTip n p) (b : Bool) (k : Lane) :
    active (X:=X) n (tipAt p b k) := by
  cases p with
  | cap t => cases t <;> exact h
  | pivot _ => exact h

theorem base_ne_B (n : Bosboom.Node X C) (p q : Tip C) (k : Lane) :
    Spot.base n≠matchB p q k := by
  unfold matchB; split
  · cases p <;> simp [tipAt]
  cases q <;> simp [tipAt]
theorem base_ne_A (n : Bosboom.Node X C) (p q : Tip C) (k : Lane) :
    Spot.base n≠matchA p q k := by
  unfold matchA; split
  · cases q <;> simp [tipAt]
  cases p <;> simp [tipAt]

theorem Strand.identifyB (top : OneColumn u.topColumn) (bot : OneColumn u.botColumn)
    (schedule : Schedule u.columns cs) (f : Strand u cs p q) (g : Strand u cs r s)
    (e : matchB (X:=X) p q k=matchB r s l) : p=r ∧ q=s ∧ k=l := by
  have h := congrArg (readLine false) e
  rw [read_B,read_B] at h
  obtain rfl := Fin.ext h
  by_cases d : down k=true
  · have ep : p=r := tip_inj (X:=X) (k:=k) (b:=true) (by simpa [matchB,d] using e)
    subst r; exact ⟨rfl,f.forward bot g,rfl⟩
  have eq : q=s := tip_inj (X:=X) (k:=k) (b:=false) (by simpa [matchB,d] using e)
  subst s; exact ⟨f.backward top schedule g,rfl,rfl⟩

theorem Strand.identifyA (top : OneColumn u.topColumn) (bot : OneColumn u.botColumn)
    (schedule : Schedule u.columns cs) (f : Strand u cs p q) (g : Strand u cs r s)
    (e : matchA (X:=X) p q k=matchA r s l) : p=r ∧ q=s ∧ k=l := by
  have h := congrArg (readLine true) e
  rw [read_A,read_A] at h
  obtain rfl := Fin.ext h
  by_cases d : down k=true
  · have eq : q=s := tip_inj (X:=X) (k:=k) (b:=false) (by simpa [matchA,d] using e)
    subst s; exact ⟨f.backward top schedule g,rfl,rfl⟩
  have ep : p=r := tip_inj (X:=X) (k:=k) (b:=true) (by simpa [matchA,d] using e)
  subst r; exact ⟨rfl,f.forward bot g,rfl⟩

end Weave
#print axioms Weave.Strand.identifyB
#print axioms Weave.Strand.identifyA
