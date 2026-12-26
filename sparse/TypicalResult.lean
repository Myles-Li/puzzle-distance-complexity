-- 将确定性余量和统计余量分列后，只放大真实键超额。通过概率和失败回退共用一个证书。
import sparse.TypicalCost
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H l v : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}
variable (g : Guide n k b R s J W) (f : Pieces k h)

def regularSet (c x : Nat) (A : Board) := g.protectedOK A c ∧ g.actual f A≤x

theorem sample (roster : Roster (Regular n) M B)
    (ok : Margins n k R J W c t d) (dw : W≤D*D)
    (wide : L*checks k R J≤2^d) (limit : L*realAverage f n b R J D≤x) :
    L*total M (fun j => indicator (¬g.regularSet f c x (B j))) ≤ 2*M := by
  have pair (P Q : Prop) : indicator (¬(P ∧ Q))≤indicator (¬P)+indicator (¬Q) := by
    by_cases z : P <;> by_cases q : Q <;> simp [z,q,indicator]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ (fun _ _ => pair _ _))) ?_
  rw [total_add,Nat.mul_add,Nat.two_mul M]
  exact Nat.add_le_add ((g.secure roster ok).discard wide) (markov (g.budget f roster dw) limit)

theorem regular_run (prices : Sizes b a H J c k) (ok : g.regularSet f c x A)
    (cost : 9000000*((overhead f n b R s J W+x)+routing n k b R s W J a H)≤y)
    (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+y) := by
  have inv := Nat.le_trans (g.pay f (of_sol sol.choose_spec))
    (Nat.add_le_add_left ok.2 (overhead f n b R s J W))
  exact (g.direct f prices ok.1 inv sol).weaken (Nat.add_le_add_left cost _)

theorem avg_rare (roster : Roster (Regular n) M B) (hn : 5≤n)
    (rt : Root n l) {P : Board → Prop}
    (success : ∀ A, P A → ∀ p, SlideCore.Solvable n A p → Run n A id p (corner n) (md n A p+y))
    (sample : L*total M (fun j => indicator (¬P (B j)))≤2*M)
    (back : K*(n*n*l)≤L*v) :
    weighted n M B (opt n) ≤ weighted n M B (rawMD n) + readers n M B*(2*(y+2*v)) := by
  refine combine (F:=fun A => y+K*(n*n*l)*indicator (¬P A)) roster hn ?_ ?_
  · rintro A ⟨p,sol⟩
    dsimp only
    rw [legal_md sol]
    by_cases e : P A
    · exact Nat.le_trans (opt_le (success _ e _ sol)) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    rw [yes e,Nat.mul_one]
    exact Nat.le_trans (opt_le (square_bound hn rt sol)) (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  refine Mean.add (Mean.constant (fun _ _ => Nat.le_refl y)) ?_
  unfold Mean;rw [total_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ back) ?_
  rw [Nat.mul_comm L v,Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left v sample) (Nat.le_of_eq ?_)
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem opt_rare (roster : Roster (Regular n) M B) (hn : 5≤n)
    {P : Board → Prop}
    (success : ∀ A, P A → ∀ p, SlideCore.Solvable n A p → Run n A id p (corner n) (md n A p+y))
    (sample : L*total M (fun j => indicator (¬P (B j)))≤2*M) :
    L*weighted n M B (fun A => indicator (rawMD n A+y<opt n A)) ≤ 4*readers n M B := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_))
    (legal_filter (F:=fun A => indicator (¬P A)) roster hn sample)
  rintro A ⟨p,w⟩
  by_cases e : rawMD n A+y<opt n A
  · have fail : ¬P A := by
      intro ok
      have l := opt_le (success _ ok _ w)
      rw [legal_md w] at e
      omega
    rw [yes e,yes fail];exact Nat.le_refl _
  rw [no e];exact Nat.zero_le _

#print axioms sample
#print axioms regular_run
#print axioms avg_rare
#print axioms opt_rare
end Ticket.Guide
