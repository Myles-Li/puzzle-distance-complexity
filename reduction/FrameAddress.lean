-- SPDX-License-Identifier: MIT
import RibbonPosition

/-! 有向点地址的双向编码。列内左、右翼横向相反，
    同向匹配的两端使用同一编号但分别占 A、B 两个逻辑点。 -/
namespace Weave
open RibbonLayout Scene Bosboom
variable {X C : Type} {a b : Bool} {s t : Spot X C}

theorem reverse_twice (k : Lane) : reverseLane (reverseLane k)=k := by
  apply Fin.ext
  simp only [reverseLane]
  omega

def fromLane (k : Lane) := (k.val%2 == 1, decide (2≤k.val))

theorem lane_back (a t : Bool) : fromLane (orderLane a t)=(a,t) := by
  cases a <;> cases t <;> rfl

theorem lane_forth (k : Lane) : orderLane (fromLane k).1 (fromLane k).2=k := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
    rcases k with ⟨v,h⟩
    simp [Fin.ext_iff]
    omega
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

def readCap (z : Tag C) (b : Bool) (k : Lane) : Bool × Spot X C :=
  ((fromLane k).1,.cap z b (fromLane k).2)

def readPlace : Place X C → Bool × Spot X C
  | .frame (.varIn x) => (true,.base (.main (.var x)))
  | .frame (.varOut x) => (false,.base (.main (.var x)))
  | .frame (.segIn z) => (true,.base (.main (.seg z.1 z.2)))
  | .frame (.segOut z) => (false,.base (.main (.seg z.1 z.2)))
  | .frame (.auxIn z) => (true,.base (.aux z.1 z.2))
  | .frame (.auxOut z) => (false,.base (.aux z.1 z.2))
  | .frame (.north z i) => readCap (.frame z) true i
  | .frame (.south z i) => readCap (.frame z) false (reverseLane i)
  | .box i (.pivot k h) => (h != down k,.pivot i k)
  | .box i (.wing k r u) => readCap (.wing i k) (!r) (if down k then u else reverseLane u)

theorem read_place (a : Bool) (s : Spot X C) : readPlace (place a s)=(a,s) := by
  cases s with
  | base v =>
    rcases v with w|⟨_,_⟩
    · cases w <;> cases a <;> rfl
    cases a <;> rfl
  | pivot i k =>
    cases e : down k <;> cases a <;> simp [place,readPlace,e]
  | cap z b t =>
    cases z with
    | frame => cases b <;> simp [place,readPlace,readCap,reverse_twice,lane_back]
    | wing i k => cases e : down k <;> simp [place,readPlace,e,readCap,reverse_twice,lane_back]

theorem place_read (v : Place X C) : place (readPlace v).1 (readPlace v).2=v := by
  cases v with
  | frame w =>
    cases w <;> simp [place,mainIn,mainOut,readPlace,readCap,lane_forth,reverse_twice]
  | box i w =>
    cases w with
    | pivot k h =>
      cases e : down k <;> cases h <;> simp [place,readPlace,e]
    | wing k r t =>
      cases e : down k <;> simp [place,readPlace,e,readCap,lane_forth,reverse_twice]

theorem place_inj (e : place a s=place b t) : a=b ∧ s=t := by
  have h := congrArg readPlace e
  rwa [read_place,read_place,Prod.mk.injEq] at h

theorem place_ok (n : Nat) (a : Bool) (s : Spot X C) :
    (place a s).ok n ↔ active n s := by
  cases s with
  | base v => cases v <;> rfl
  | pivot => rfl
  | cap z => cases z <;> rfl

#print axioms place_inj
#print axioms place_ok
#print axioms place_read
end Weave
