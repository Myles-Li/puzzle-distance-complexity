-- SPDX-License-Identifier: MIT
import GeoLine
set_option maxHeartbeats 1000000
/-!
一圈的右转、返程、左转。明确作用的原像和像，便于独立分析中央的交换。
-/
namespace Geo
def tailLap (X Q u w : Int) : Flow :=
  compose (line (X,w) (Q,w)) (compose (line (Q,w) (Q,u+1)) (line (Q,u+1) (X,u+1)))

def plainLap (X Q u w : Int) : Flow := compose (line (X,u) (X,w)) (tailLap X Q u w)

def plainPair (X Q u w : Int) : Flow :=
  compose (plainLap X Q u w) (plainLap X Q (u+1) (w-1))

variable {X Q u w : Int} {v : XY} {n : Nat}

theorem tailLap_mid (r : X<Q) (h : v.1<Q) (lo : u+1<v.2) (hi : v.2<w) :
    tailLap X Q u w v = ⟨v,0⟩ := by
  simp only [tailLap,compose,line_down (Int.le_of_lt r),line_left (by omega : u+1≤w),
    line_up (Int.le_of_lt r)]
  repeat' first | rfl | omega | (split <;> try simp only)

theorem tailLap_inv (r : X<Q) (h : (tailLap X Q u w v).pos.1<Q)
    (lo : u+1<(tailLap X Q u w v).pos.2) (hi : (tailLap X Q u w v).pos.2<w) :
    tailLap X Q u w v = ⟨v,0⟩ := by
  have gap : u+1≤w := by omega
  revert h lo hi
  simp only [tailLap,compose,line_down (Int.le_of_lt r),line_left gap,
    line_up (Int.le_of_lt r)]
  repeat' first | rfl | omega | (split <;> try simp only) | trivial | intro

theorem sound_tailLap (hx : 1≤X) (hq : Q≤n) (xq : X<Q) (hu : 1≤u)
    (hw : w≤n) (uw : u+1≤w) : Sound n (X,w) (X,u+1) (tailLap X Q u w) := by
  unfold tailLap
  apply Sound.join (b:=(Q,w))
  · apply sound_line <;> simp [ClearRows.InBoard] <;> omega
  apply Sound.join (b:=(Q,u+1))
  all_goals apply sound_line <;> simp [ClearRows.InBoard] <;> omega

end Geo
