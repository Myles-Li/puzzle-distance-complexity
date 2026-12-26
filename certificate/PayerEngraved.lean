-- SPDX-License-Identifier: MIT
-- 保留最下方一带主圈的整段编号，两个方向各选择一组齿侧的数字。
import PayerCheckpoint
open ClearRows
namespace Geo.Comb
open Payer
set_option maxHeartbeats 1200000
variable {n h k i m a z : Nat} {e : Int} {l : Loom n k h}

def starts (v : Bool) (i : Nat) := 8*i+(if v then 5 else 1)
def stripCol (v : Bool) (i : Nat) : Int := 4*(i:Int)+(if v then 8 else 6)
def origin (n : Nat) (v : Bool) (i : Nat) := actual n (stripCol v i,3)
def advance (n : Nat) (v : Bool) (i : Nat) := actual n (stripCol v i,if v then 4 else 2)

def BandZero (l : Loom n k h) (z : Nat) :=
  ∃ lo : 1≤k, ∀ i, i<12*k-2 → z+i<l.p.count ∧
    l.p.point (z+i)=actual n ((redStrip 0 lo).point i)

theorem engraved (room : Room n k h e) : ∃ l : Loom n k h, Teeth l ∧ ∃ z,BandZero l z := by
  obtain ⟨a,inside,spans⟩ := red_tracks room.enough h
  obtain ⟨b,within,two⟩ := blue_chain k h
  have fa : a.Fits n := fun _ mem => (room.valid (red_in (inside _ mem))).1
  have fb : b.Fits n := fun _ mem => (room.valid (blue_in (within _ mem))).1
  let l : Loom n k h :=
    ⟨a.close fa (by simp [Adj]),b.close fb (by simp [Adj]),
      fun _ mem => inside _ (Arc.closed_has mem),
      fun _ mem => within _ (Arc.closed_has mem),
      fun j hj i hi => Arc.closed_step ((spans j hj).step (redStrip_step hi)),
      fun j hj i hi => Arc.closed_step (two j hj i hi)⟩
  refine ⟨l,?_,?_⟩
  case refine_2 =>
    obtain ⟨z,proof⟩ := spans 0 (Nat.zero_le _)
    exact ⟨z,room.enough,fun i hi => ⟨(proof i hi).1,congrArg (actual n) (proof i hi).2⟩⟩
  intro j hj i hi
  obtain ⟨off,keep⟩ := spans j hj
  refine ⟨off+(8*i+4),?_,?_,?_⟩
  · change off+(8*i+4)+5<a.count
    have endAt := keep (8*i+4+5) (by simp only [redStrip];omega)
    omega
  · change actual n (a.point _) = _
    rw [(keep (8*i+4) (by simp only [redStrip];omega)).2,crest_root (i:=i) (k:=k) j (by omega)]
    rfl
  intro m hm
  change actual n (a.point _) = _
  rw [Nat.add_assoc off,Nat.add_assoc off,
    (keep (8*i+4+1+m) (by simp only [redStrip];omega)).2,crest_spot j hi hm]
  rfl


theorem BandZero.peak (o : BandZero l z) (hi : m+1<k) : Peak l 0 m (z+(8*m+4)) := by
  obtain ⟨lo,p⟩ := o
  refine ⟨?_,?_,?_⟩
  · have := (p (8*m+4+5) (by omega)).1
    omega
  · rw [(p (8*m+4) (by omega)).2,crest_root (i:=m) (k:=k) 0 (by omega)]
    rfl
  intro j hj
  rw [Nat.add_assoc z,Nat.add_assoc z,(p (8*m+4+1+j) (by omega)).2,crest_spot 0 hi hj]
  rfl

theorem BandZero.mark (o : BandZero l z) (v : Bool) (hi : i+1<k) :
    z+starts v i+1<l.p.count ∧ l.p.point (z+starts v i)=origin n v i ∧
    l.p.point (z+starts v i+1)=advance n v i := by
  obtain ⟨lo,p⟩ := o
  have len : starts v i+1<12*k-2 := by unfold starts;split <;> omega
  rw [Nat.add_assoc z]
  refine ⟨(p _ len).1,?_,?_⟩
  · rw [(p (starts v i) (by omega)).2]
    unfold origin
    apply congrArg (actual n)
    cases v <;> simp [starts,stripCol]
    all_goals
      simp only [redStrip,Payer.first,liftRed]
      repeat' first | split | (simp only [Prod.mk.injEq,and_true,true_and] <;> omega)
  rw [(p _ len).2]
  unfold advance
  apply congrArg (actual n)
  cases v <;> simp [starts,stripCol]
  all_goals
    simp only [redStrip,Payer.first,liftRed]
    repeat' first | split | (simp only [Prod.mk.injEq,and_true,true_and] <;> omega)

#print axioms engraved
#print axioms BandZero.peak
#print axioms BandZero.mark
-- MARKER
end Geo.Comb
