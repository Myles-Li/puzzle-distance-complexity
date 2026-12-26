-- 把上游判定间隔直接变成“仅问距离”的间隔，预算严格小于边长。
import LoopApprox
namespace LoopLock.Tours

def cut (vs : List Int) (T : Nat) : Nat := 5*vs.length+2*T+2

theorem lower_distance {vs : List Int} {es : List Slot} {n : Int}
    (g : Graph vs es 3) (board : side vs 3 ≤ n) :
    2*opt vs es + 5*vs.length ≤ distance n (graphBoard n vs es 3) (graph_reachable g board) := by
  have e := graph_distance g board
  have h := close_bound g.points es
  omega

theorem transfer_gap {vs : List Int} {es : List Slot} {n : Int} {T R a b : Nat}
    (g : Graph vs es 3) (board : side vs 3 ≤ n) (m : 3 ≤ vs.length)
    (pos : 0 < R) (small : 7*(R*a) < 2*b) (large : 4*(R*(a+b)) ≤ vs.length)
    (lo : vs.length ≤ T) (hi : T < 2*vs.length) :
    let d := distance n (graphBoard n vs es 3) (graph_reachable g board)
    let k := cut vs T
    (k : Int) < n ∧ 7*vs.length + 2 ≤ k ∧
    (opt vs es ≤ T → d ≤ k) ∧
    (num R a b * T < den R b * opt vs es → (a+b)*k < b*d) ∧
    0 < den R b ∧ R * num R a b < (R+1) * den R b := by
  have x := upper_distance g board m
  have y := lower_distance g board
  have z := board
  unfold side at z
  refine ⟨?_,?_,?_,?_,transfer_strict pos small⟩
  · unfold cut; omega
  · unfold cut; omega
  · intro h; unfold cut; omega
  · intro h
    apply Nat.lt_of_not_ge
    intro r
    have t := transfer_ineq (a:=a) (b:=b) lo y (Nat.le_refl (cut vs T)) r
    have s := transfer_large (Nat.le_trans large lo) t
    exact Nat.not_le_of_gt h s

-- 固定分母 R=672，对应常数 1/2352。
theorem gap_672 {vs : List Int} {es : List Slot} {T a b : Nat}
    (g : Graph vs es 3) (m : 3 ≤ vs.length)
    (small : 2352*a < b) (large : 2688*(a+b) ≤ vs.length)
    (lo : vs.length ≤ T) (hi : T < 2*vs.length) :
    let n := side vs 3
    let d := distance n (graphBoard n vs es 3) (graph_reachable g (Int.le_refl _))
    let k := cut vs T
    n = 9*(vs.length : Int)+1 ∧ (k : Int) < n ∧ 7*vs.length+2 ≤ k ∧
    (opt vs es ≤ T → d ≤ k) ∧
    (num 672 a b * T < den 672 b * opt vs es → (a+b)*k < b*d) ∧
    0 < den 672 b ∧ 672 * num 672 a b < 673 * den 672 b := by
  refine ⟨?_,transfer_gap g (Int.le_refl _) m (by decide) (by omega) (by omega) lo hi⟩
  unfold side
  omega

#print axioms transfer_gap
#print axioms gap_672
end LoopLock.Tours
