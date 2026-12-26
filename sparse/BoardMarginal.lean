-- 不只计算空格归角后的期望。对初盘直接保留可解性指示函数，再计算每一格上标签边缘分布。
import sparse.BoardParity
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift
variable {n M : Nat} {A : Nat → Board} {p q : Cell}

theorem full_image {B : Board} (u : Regular n B) (w : Cell → Nat) :
    Whole n (fun x => w (B x))=Whole n w := by
  let g := fun i => B (Freight.square n i)
  have sep : Sep (n*n) g := fun i j hi hj eq => square_sep _ _ _ hi hj (u.inj eq)
  have on (i) (hi : i<n*n) : inside n (g i) := u.board.valid _ (square_inside hi)
  exact Nat.le_antisymm (below_whole sep on w) (inc_total (square_sep n)
    (fun _ hi => full sep on (Nat.le_refl _) (square_inside hi)) w)

theorem unconditioned (r : Roster (Regular n) M A) (hp : inside n p) (w : Cell → Nat) :
    (n*n)*total M (fun a => w (A a p)) = M*Whole n w := by
  have h : total (n*n) (fun _ => total M (fun a => w (A a p))) =
      total (n*n) (fun i => total M (fun a => w (A a (Freight.square n i)))) := by
    apply total_change
    intro i hi
    have e := r.closed (swap p (Freight.square n i)) (fun _ v => v.sw hp (square_inside hi))
      (fun _ _ => swap_twice _ _ _) (fun B => w (B p))
    simpa only [swap,exchange,if_true] using e
  rw [total_const,transpose (n*n) M (fun i a => w (A a (Freight.square n i)))] at h
  refine Eq.trans h ?_
  rw [←total_const M (Whole n w)]
  apply total_change
  intro a ha
  exact full_image (r.ok _ ha) w

noncomputable def readers (n M : Nat) (A : Nat → Board) :=
  total M (fun a => accept n (A a))

theorem at_label (hn : 5≤n) (r : Roster (Regular n) M A)
    (hp : inside n p) (q : Cell) (k : Nat) :
    (n*n)*total M (fun a => accept n (A a) * (if A a p=q then k else 0)) =
      readers n M A * Whole n (fun x => if x=q then k else 0) := by
  let g := fun B : Board => if B p=q then k else 0
  have kept (B : Board) (x y : Cell) (qx : q≠x) (qy : q≠y) :
      g (rename x y B) = g B := by
    have eq : rename x y B p = q ↔ B p=q := by
      have lock : exchange x y q=q := by simp [exchange,qx,qy]
      exact ⟨fun h => exch_inj x y (h.trans lock.symm), fun a => by rw [rename,a,lock]⟩
    simp [g,eq]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [Nat.mul_left_comm 2 (n*n),←Nat.mul_assoc 2,readers,half_all hn r]
  rw [half hn r q g kept]
  exact unconditioned r hp (fun x => if x=q then k else 0)

theorem marginal (hn : 5≤n) (r : Roster (Regular n) M A)
    (hp : inside n p) (w : Cell → Nat) :
    (n*n)*total M (fun a => accept n (A a) * w (A a p)) = readers n M A * Whole n w := by
  let W := fun i (x : Cell) => if x=Freight.square n i then w x else 0
  have sum (x : Cell) (hx : inside n x) : total (n*n) (fun i => W i x) = w x := by
    refine Eq.trans (total_change _ ?_) (whole_spot hx (w x))
    intro i _
    simp [W,eq_comm]
  have g (i : Nat) (hi : i<n*n) :
      n*n*total M (fun a => accept n (A a) * W i (A a p)) =
      readers n M A * w (Freight.square n i) := by
    have h := at_label hn r hp (Freight.square n i) (w (Freight.square n i))
    rw [whole_spot (square_inside hi)] at h
    refine Eq.trans ?_ h
    apply congrArg (fun x => n*n*x)
    apply total_change
    intro a _
    dsimp only [W]
    split
    · rename_i e;rw [e]
    · rfl
  have h := total_change (n*n) g
  rw [total_mul,total_mul,transpose (n*n) M (fun i a => accept n (A a) * W i (A a p))] at h
  refine Eq.trans ?_ h
  apply congrArg (fun x => n*n*x)
  apply total_change
  intro a ha
  rw [total_mul,sum _ ((r.ok _ ha).board.valid _ hp)]

#print axioms marginal
end SampleFlux
