-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterVoucher
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {E W : List (Number n)} {gs : List (GroupD n)}

-- W 可列出所有额外被跟踪的牌。各表可重复、重叠，W 无须按重复次数列牌。
def Uses (gs : List (GroupD n)) (E W : List (Number n)) :=
  ∀ g,g∈gs → ∀ i,i∈g.pattern → i∈E++W

theorem upper (ends : Ends k E) (fit : k<n) (uses : Uses gs E W)
    (paid : Paid gs 1 L Wind.flat) {z : Number n} (off : z∉E++W) :
    combined (board n k) gs ≤ L*(32*n+k*(n-1)+W.length) := by
  let u := vouchers z E W
  have check (g : GroupD n) (mem : g∈gs) : lookup (board n k) g≤tolls g u :=
    covered fit ends (paid.1 g mem).1 (uses g mem) (fun on => off (uses g mem _ on))
  have le := Nat.le_trans (total_mono _ _ gs check) (Wind.charge gs paid u)
  have value (w : List (Full (Number n))) :
      OptimalSearch.cost (fun a => Wind.flat a.2) w=w.length := by
    induction w with
    | nil => rfl
    | cons _ _ ih => rw [cost_cons,ih,List.length_cons,Nat.add_comm];rfl
  rw [value,List.length_map,show u=vouchers z E W by rfl,available,ends.1] at le
  exact le

def Catches (n k L : Nat) (E : List (Number n)) (gs : List (GroupD n)) :=
  L * (tot (signed (board n k)) (E.map (offer k))).toNat ≤
    k * max (L*score n (board n k)) (combined (board n k) gs)

theorem need (big : 2≤n) (fit : k<n) (pos : 0<k) (ends : Ends k E)
    (solve : Walk (RealEdge n) (board n k) m (rowGoal n))
    (paid : Paid gs 1 L Wind.flat) (scale : 0<L) (uses : Uses gs E W)
    (dominates : Catches n k L E gs) (free : ∃ z,z∉E++W) :
    k*(n-1)+1 ≤ W.length+32*n := by
  obtain ⟨z,off⟩ := free
  have cap := upper ends fit uses paid off
  have floor := high big fit ends solve
  have lt : k*(k*(2*(n-1))+1)≤(tot (signed (board n k)) (E.map (offer k))).toNat := by
    exact (Int.le_toNat (Int.le_trans (Int.ofNat_nonneg _) floor)).mpr floor
  have pay := Nat.le_trans (Nat.mul_le_mul_left L lt) dominates
  rw [Nat.mul_left_comm L k,md_exact ends fit solve] at pay
  have gain := Nat.le_of_mul_le_mul_left pay pos
  have strict : L*(k*(2*(n-1)))<L*(k*(2*(n-1))+1) := by rw [Nat.mul_succ];omega
  have rem : L*(k*(2*(n-1))+1)≤L*(32*n+k*(n-1)+W.length) := by omega
  have min := Nat.le_of_mul_le_mul_left rem scale
  rw [Nat.mul_left_comm k 2] at min
  omega

theorem lower (big : 2≤n) (fit : k<n) (pos : 0<k) (ends : Ends k E)
    (solve : Walk (RealEdge n) (board n k) m (rowGoal n))
    (paid : Paid gs 1 L Wind.flat) (scale : 0<L) (uses : Uses gs E W)
    (dominates : Catches n k L E gs) :
    k*(n-1)+1 ≤ W.length+32*n := by
  by_cases free : ∃ z,z∉E++W
  · exact need big fit pos ends solve paid scale uses dominates free
  have all (i : Number n) : i∈E++W := Classical.byContradiction (fun h => free ⟨i,h⟩)
  have enough := subset_len (labels n) (E++W) (clean_labels n) (fun i _ => all i)
  rw [labels,Belt.index_size,List.length_append,ends.1] at enough
  have le := Nat.mul_le_mul (Nat.le_of_lt fit) (show n-1≤n by omega)
  omega

#print axioms upper
#print axioms need
#print axioms lower
end Geo.Roster
