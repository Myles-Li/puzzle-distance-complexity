-- SPDX-License-Identifier: MIT
-- 端点依次为 X、上左、上中、上右、Y。空格按 4 到 0 的顺序通过。
import PayerBands
import PayerSquare
open ClearRows
namespace Geo.Comb
open Payer
set_option maxHeartbeats 1600000
variable {n h k j i m a : Nat} {e : Int}

def crest (j i m : Nat) : XY :=
  (4*(i:Int)+8+(if m≤1 then 0 else if m=2 then 1 else 2),
   8*(j:Int)+3+(if m=0 ∨ m=4 then 0 else 1))

def seat (n j i m : Nat) := actual n (crest j i m)

def Teeth (l : Loom n k h) :=
  ∀ j, j≤h → ∀ i, i+1<k → ∃ a,a+5<l.p.count ∧
    l.p.point a=corner n j i ∧ ∀ m,m≤4 → l.p.point (a+1+m)=seat n j i m

theorem face_zero (n j i : Nat) : seat n j i 0=crossAt n j i := by
  simp [seat,crossAt,crest,hit]

theorem five (hm : m≤4) : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega

theorem crest_spot (j : Nat) {lo : 1≤k} (hi : i+1<k) (hm : m≤4) :
    (redStrip j lo).point (8*i+4+1+m)=crest j i m := by
  rcases five hm with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [crest]
    simp only [redStrip,Payer.first,liftRed]
    repeat' first | split | (simp only [Prod.mk.injEq,and_true,true_and] <;> omega)

theorem crest_root (j : Nat) {lo : 1≤k} (hi : i<k) :
    (redStrip j lo).point (8*i+4)=lower j i := by
  simp only [redStrip,Payer.first,liftRed,lower]
  repeat' first | split | (simp only [Prod.mk.injEq,and_true,true_and] <;> omega)

theorem available_teeth (room : Room n k h e) : ∃ l : Loom n k h, Teeth l := by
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
  refine ⟨l,?_⟩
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

#print axioms crest_spot
#print axioms available_teeth

-- MARKER
end Geo.Comb
