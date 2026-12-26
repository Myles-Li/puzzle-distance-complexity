-- 完整非渐近平均估计。检验只负责保护额，层费按实际账单线性平均。
import sparse.AverageDirect
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H l : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}

namespace Guide
variable (g : Guide n k b R s J W) (f : Pieces k h)

noncomputable def billPlus (c a H l : Nat) (A : Board) :=
  9000000*(g.invoice f A + routing n k b R s W J a H) +
    K*(n*n*l)*indicator (¬g.protectedOK A c)

theorem opt_plus (hn : 5≤n) (rt : Root n l) (prices : Sizes b a H J c k)
    (sol : wins n A) :
    opt n A ≤ rawMD n A + g.billPlus f c a H l A := by
  obtain ⟨p,ok⟩ := sol
  rw [legal_md ok,billPlus]
  by_cases test : g.protectedOK A c
  · exact Nat.le_trans (opt_le (g.direct f prices test (Nat.le_refl _) ok))
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  rw [yes test,Nat.mul_one]
  exact Nat.le_trans (opt_le (square_bound hn rt ok)) (Nat.add_le_add_left (Nat.le_add_left _ _) _)

theorem bill_mean (roster : Roster (Regular n) M B)
    (ok : Margins n k R J W c t d) (dw : W≤D*D) (wide : L*checks k R J≤2^d)
    (reserve : K*(n*n*l)≤L*x) (a H : Nat) :
    Mean M B (g.billPlus f c a H l)
      (9000000*(meanBill (s:=s) f n b R J W D + routing n k b R s W J a H)+x) := by
  have const : Mean M B (fun _ => routing n k b R s W J a H) (routing n k b R s W J a H) :=
    Mean.constant (fun _ _ => Nat.le_refl _)
  refine Mean.add (((g.invoice_fee f roster dw).add const).scale 9000000) ?_
  have fail := (g.secure roster ok).discard wide
  unfold Mean
  rw [total_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ reserve) ?_
  rw [Nat.mul_comm L x,Nat.mul_assoc,Nat.mul_comm M x]
  exact Nat.mul_le_mul_left x fail

theorem combine (roster : Roster (Regular n) M B) (hn : 5≤n)
    {F : Board → Nat} (bound : ∀ A, wins n A → opt n A ≤ rawMD n A+F A)
    (budget : Mean M B F x) :
    weighted n M B (opt n) ≤ weighted n M B (rawMD n) + readers n M B * (2*x) := by
  have d : weighted n M B (opt n)≤weighted n M B (fun A => rawMD n A+F A) :=
    SampleFlux.weighted_limit bound
  have lower := legal_filter (L:=1) (x:=x) (F:=F) roster hn (by
    rw [Nat.one_mul,Nat.mul_comm x];exact budget)
  rw [Nat.one_mul,Nat.mul_comm (2*x)] at lower
  refine Nat.le_trans d ?_
  simp only [weighted,Nat.mul_add,total_add]
  exact Nat.add_le_add (Nat.le_refl _) lower
end Guide

def meanLimit (f : Pieces k h) (n b R s W J a H D x : Nat) :=
  2*(9000000*(Guide.meanBill (s:=s) f n b R J W D+routing n k b R s W J a H)+x)

theorem mean_solution (roster : Roster (Regular n) M B) (hn : 5≤n) (rt : Root n l)
    (z : Program n k b R s W J) (f : Pieces k h)
    (prices : Sizes b a H J c k) (ok : Guide.Margins n k R J W c t d)
    (dw : W≤D*D) (wide : L*Guide.checks k R J≤2^d) (reserve : K*(n*n*l)≤L*x) :
    weighted n M B (opt n) ≤ weighted n M B (rawMD n) +
    readers n M B * meanLimit f n b R s W J a H D x := by
  obtain ⟨g⟩ := guide z
  exact Guide.combine roster hn (fun _ sol => g.opt_plus f hn rt prices sol)
    (g.bill_mean f roster ok dw wide reserve _ _)

theorem typical_solution (roster : Roster (Regular n) M B) (hn : 5≤n)
    (z : Program n k b R s W J) (f : Pieces k h)
    (prices : Sizes b a H J c k) (ok : Guide.Margins n k R J W c t d)
    (dw : W≤D*D) (wide : L*Guide.checks k R J≤2^d)
    (limit : L*Guide.meanBill (s:=s) f n b R J W D≤x) :
    L*weighted n M B (SampleFlux.exceeds n (x+routing n k b R s W J a H)) ≤
      4*readers n M B := by
  obtain ⟨g⟩ := guide z
  refine Nat.le_trans (Nat.mul_le_mul_left _ (SampleFlux.weighted_limit ?_))
    (g.typical f roster hn ok dw wide limit)
  intro A sol
  obtain ⟨p,w⟩ := sol
  unfold SampleFlux.exceeds
  by_cases safe : g.passes f c x A
  · have e := opt_le (g.direct f prices safe.1 safe.2 w)
    rw [legal_md w,if_neg (Nat.not_lt_of_ge e)]
    exact Nat.zero_le _
  rw [yes safe]
  split <;> omega

#print axioms mean_solution
#print axioms typical_solution
end Ticket
