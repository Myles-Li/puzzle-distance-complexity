-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterPass
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {i : Number n} {f : Menu n} {h : Nat} {u v r : Int}

def Connected (i : Number n) (f : Menu n) (c b : XY) (h : Nat) :=
  Pass i f c (n,n) c b (h*bag f) ∧ Pass i f c b c (n,n) (h*bag f)

theorem return_step (hc : InBoard n c) (ha : InBoard n a) (hb : InBoard n b)
    (low : c.1<a.1) (down : c.1<b.1) (link : Adj a b)
    (prior : Connected i f c b h) : Connected i f c a (h+1) := by
  have off : c≠a := by intro eq;subst a;omega
  have away : c≠b := by intro eq;subst b;omega
  have back : Adj b a := by unfold Adj at *;omega
  have p := aside hc ha hb off away link i f
  have q := aside hc hb ha away off back i f
  unfold Connected
  rw [Nat.succ_mul]
  exact ⟨prior.1.chain q,(p.chain prior.2).mono (by omega)⟩

-- 受跟踪牌的下方与右下角以横直线相通，不必触碰这张牌。
theorem contact (hc : InBoard n c) (hb : InBoard n b) (low : c.1<b.1)
    (i : Number n) (f : Menu n) : Connected i f c b (2*n) := by
  have aux (d : Nat) (v : XY) (hv : InBoard n v) (lt : c.1<v.1)
      (cap : 2*(n:Int)≤v.1+v.2+d) : Connected i f c v d := by
    have home (d) : Connected i f c ((n:Int),(n:Int)) d :=
      ⟨(still _ _ _ _).mono (Nat.zero_le _),(still _ _ _ _).mono (Nat.zero_le _)⟩
    induction d generalizing v with
    | zero =>
      have corner : v=((n:Int),(n:Int)) := by
        unfold InBoard at hv
        apply Prod.ext <;> dsimp <;> omega
      rw [corner]; exact home _
    | succ d ih =>
      have box := hv
      unfold InBoard at box
      by_cases up : v.1<(n:Int)
      · have inside : InBoard n (v.1+1,v.2) := by simp only [InBoard];omega
        have ok := ih _ inside (by dsimp;omega) (by dsimp;omega)
        exact return_step hc hv inside lt (by dsimp;omega) (by simp [Adj]) ok
      by_cases left : v.2<(n:Int)
      · have inside : InBoard n (v.1,v.2+1) := by simp only [InBoard];omega
        have ok := ih _ inside lt (by dsimp;omega)
        exact return_step hc hv inside lt lt (by simp [Adj]) ok
      have corner : v=((n:Int),(n:Int)) := by apply Prod.ext <;> dsimp <;> omega
      rw [corner]; exact home _
  exact aux (2*n) b hb low (by unfold InBoard at hb;omega)

-- 空格由下方绕至相邻列上方，交换一次，再由下方跟上。
theorem one (row : 1≤r ∧ r+1≤n) (old : 1≤u ∧ u≤n) (new : 1≤v ∧ v≤n)
    (near : u+1=v ∨ v+1=u) (i : Number n) (f : Menu n) :
    Pass i f (r,u) (r+1,u) (r,v) (r+1,v) (4*bag f+f ((some i,false),decide (u<v))) := by
  have a : InBoard n (r,u) := by simp [InBoard];omega
  have b : InBoard n (r,v) := by simp [InBoard];omega
  have c : InBoard n (r+1,u) := by simp [InBoard];omega
  have d : InBoard n (r+1,v) := by simp [InBoard];omega
  have ne : u≠v := by omega
  have r1 := aside a c d (by simp <;> omega) (by simp <;> omega) (.inl ⟨rfl,near⟩) i f
  have r2 := aside a d b (by simp <;> omega) (by simp [ne]) (by simp [Adj]) i f
  have r3 := advance b a (.inl ⟨rfl,near.symm⟩) i f
  have r4 := aside b a c (by simp [Ne.symm ne]) (by simp <;> omega) (by simp [Adj]) i f
  have r5 := aside b c d (by simp <;> omega) (by simp <;> omega) (.inl ⟨rfl,near⟩) i f
  have all := (((r1.chain r2).chain r3).chain r4).chain r5
  simp [vertical,direction,show ¬r<r by omega] at all
  exact all.mono (by omega)

#print axioms contact
#print axioms one
end Geo.Roster
