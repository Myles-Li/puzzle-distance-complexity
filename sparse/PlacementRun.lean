-- 以总位移而非全盘直径为每次跳距计费的预排与收尾定理。
import sparse.PlaceStart
namespace LocalPlacement
open SlideCore SlideNet SharedLine SharedGrid Freight

variable {n k N M : Nat} {b : Cell} {F G : Seq}

theorem weight_constant (w : Width n k) (m : M ≤ n*n)
    {T D R X : Nat} (ht : T ≤ D + 2*n*(n*n-N)) (r : R ≤ 2*(n*n)) (x : X ≤ 2*n) :
    12000*(X+9*k + (T + R + M*(51*k) + 2*n + 9*k)) ≤
      10000000*(D + n*(n*n-N) + n*n*k) := by
  have hk := w.low
  have hn := w.lo
  have a := Nat.mul_le_mul_right k (show 1 ≤ k by omega)
  rw [Nat.one_mul] at a
  have b := Nat.mul_le_mul_right n (show 1 ≤ n by omega)
  rw [Nat.one_mul] at b
  have c := Nat.mul_le_mul_left (n*n) (show 1 ≤ k by omega)
  rw [Nat.mul_one] at c
  have u := Nat.mul_le_mul_right k m
  have cost := Nat.zero_le (n*(n*n-N))
  rw [Nat.mul_assoc] at ht
  rw [Nat.mul_left_comm M 51]
  omega

theorem begin_move (w : Width n k) (src : Homes n k M b F) (goal : Homes n k M b G)
    (cover : AllGoals n k M b G) (hb : inside n b) (safe : Safe k b)
    (A : Board) :
    ∃ B, Run n A B b b (12000*(toll k b (anchor k (0,0)) +
      (energy n M G F (0,0) + M*(51*k) + 2*n+9*k))) ∧
      ∀ j, j < M → B (G j) = A (F j) := by
  have origin : inside n (0,0) := by
    have := hb.1
    exact ⟨by change 0<n;omega,by change 0<n;omega⟩
  have start := anchor_ok w origin
  obtain ⟨C,r0,e0⟩ := jump_here w hb start.1 (Or.inl safe) start.2.1 A
  have labels : Holds M (fun j => A (F j)) F C := by
    intro i hi
    rw [e0 _ (Or.inl (src.safe i hi)),
        sw_fixed _ (src.full i hi) (allowed_ne w (range_ok src hi) _)]
  have init : State n k M b G F (0,0) (anchor k (0,0)) :=
    ⟨origin, Or.inr rfl,fun _ hi => Or.inl (range_ok src hi),
      fun _ hi => allowed_ne w (range_ok src hi) _,src.distinct,
      fun _ _ _ => by simp [rowRank]⟩
  obtain ⟨B,r1,done⟩ := solve_remaining w goal cover init labels hb safe M bad_le
  refine ⟨B,?_,done⟩
  rw [Nat.mul_add]
  exact r0.trans r1

end LocalPlacement

namespace SharedGrid
open SlideCore SlideNet SharedLine Freight LocalPlacement

theorem placement : Placement 10000000 := by
  intro n k N f g b hk hn hi src dst hb safe A
  have w : Width n k := ⟨hk,hn,hi⟩
  obtain ⟨M,F,G,le,hf,hg,oldF,oldG,all,cost⟩ := complete src dst
  obtain ⟨B,run,done⟩ := begin_move w hf hg all hb safe A
  have origin : inside n (0,0) := by
    have := hb.1
    exact ⟨by change 0<n;omega,by change 0<n;omega⟩
  have cap := dist_cap hb (anchor_ok w origin).1
  have rank := Nat.sub_le (2*(n*n)) (rowRank n (0,0))
  refine ⟨B,run.weaken (weight_constant w (bounded hf.distinct hf.inside) cost rank cap),?_⟩
  intro j hj
  rw [← oldF j hj,← oldG j hj,done j (by omega)]

#print axioms placement
end SharedGrid
