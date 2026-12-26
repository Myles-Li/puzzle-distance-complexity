/-
SPDX-License-Identifier: MIT
初始错位只出现在坐标和不超过三的左上角。若不越过 2n-4 的增量门槛，
则这些牌从未移动。由空格行列和守恒得到必要高度，再由一步至多改一分得到距离下界。
-/
import TinySeed
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


def untouched (y : Normal n) :=
  ∀ i, (tiny n).1 i≠(rowGoal n).1 i → y.1 i=(tiny n).1 i

theorem accounting (u : untouched y) :
    score n y=score n (tiny n)+displacement n y (tiny n) := by
  have eq : weight (rowGoal n) y=fun i => weight (rowGoal n) (tiny n) i+weight y (tiny n) i := by
    funext i
    unfold weight
    by_cases same : (tiny n).1 i=(rowGoal n).1 i
    · rw [same,md_symm (y.1 i) ((rowGoal n).1 i)]
      simp [md]
    rw [u _ same]
    simp [md]
  rw [score,manhattan,eq,total_add]
  rfl

theorem fixed (big : 3≤n) (p : Under n (score n (tiny n)+D n) (tiny n) k y) :
    untouched y := by
  induction p with
  | start => exact fun _ _ => rfl
  | @step k y z pre edge _ ih =>
    have cheap := pre.last
    have same := accounting ih
    have mass := balance pre.path
    have enough := deficit y (tiny n)
    have old := (walk_full (solved big).1 pre.path).1.blank
    have position : 4<y.2.1+y.2.2 := by
      rw [corner big] at mass
      simp only [potential,rowGoal,InBoard,D] at mass old cheap
      omega
    intro i wrong
    have off : y.1 i≠z.2 := by
      rw [ih _ wrong]
      intro e
      have old := support n i wrong
      rw [e] at old
      have step := edge.2.2.1
      unfold Adj at step
      omega
    rw [edge.2.2.2.1]
    simp only [scatter,if_neg off]
    exact ih _ wrong

theorem isolated (big : 3≤n) (p : Under n (score n (tiny n)+D n) (tiny n) k y)
    (ne : y≠tiny n) : score n (tiny n)<score n y := by
  have acc := accounting (fixed big p)
  have ne0 : displacement n y (tiny n)≠0 := by
    intro zero
    have ok := (solved big).1
    exact ne (zero_move (walk_full ok p.path) ok.1 zero).symm
  omega

theorem strict (big : 3≤n) (gain : score n y<score n (tiny n)) :
    ¬Under n (score n (tiny n)+D n) (tiny n) k y := by
  intro p
  have := accounting (fixed big p)
  omega

theorem lower (big : 3≤n) (p : Walk (RealEdge n) (tiny n) k y)
    (gain : score n y<score n (tiny n)) :
    2*D n+score n (tiny n)≤k+score n y := by
  obtain ⟨u,l,r,a,b,sum,high⟩ :=
    (split_at_high (score n (tiny n)+D n) p).resolve_left (strict big gain)
  have start := md_walk (clean_labels n) (complete_labels n) (reverse_path a) (rowGoal n)
  have finish := md_walk (clean_labels n) (complete_labels n) b (rowGoal n)
  unfold score at *
  omega

theorem exact_solution (big : 3≤n) :
    Exact (RealEdge n) (tiny n) (rowGoal n) (2*D n+4) := by
  refine ⟨route big,?_⟩
  intro k p
  have low := lower big p (by rw [four big,zero_score];decide)
  rw [four big,zero_score] at low
  omega

theorem bounded (big : 3≤n) :
    Under n (score n (tiny n)+D n+1) (tiny n) (2*D n+4) (rowGoal n) := by
  rcases split_at_high (score n (tiny n)+D n+1) (route big) with p|⟨u,l,r,a,b,sum,high⟩
  · exact p
  have start := md_walk (clean_labels n) (complete_labels n) (reverse_path a) (rowGoal n)
  have finish := score_le b
  have four' := four big
  unfold score at *
  omega

theorem first (big : 3≤n) : Exit.First n (tiny n) (2*D n+1) := by
  have path := route big
  rw [show 2*D n+4=((2*D n+1)+1)+1+1 by omega] at path
  constructor
  · cases path with
    | snoc p e =>
      cases p with
      | snoc q f =>
        cases q with
        | snoc w g =>
          have endp := score_le (Walk.snoc (Walk.snoc (Walk.snoc .root g) f) e)
          exact ⟨_,w,by rw [four big];omega⟩
  intro y l short p
  apply Nat.le_of_not_lt
  intro gain
  have := lower big p gain
  omega

#print axioms exact_solution
#print axioms bounded
#print axioms first
end Geo.Basin.Tiny
