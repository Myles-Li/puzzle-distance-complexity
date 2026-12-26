-- 逐盘证书及典型判据。通过后直接获得真实滑步，判据本身只看静态的格集合命中数和正超额。
import sparse.AverageSafe
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}

variable (g : Guide n k b R s J W) (f : Pieces k h)

theorem direct (prices : Sizes b a H J c k) (ok : g.protectedOK A c)
    (bill : g.invoice f A≤x) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+9000000*(x+routing n k b R s W J a H)) := by
  have board := of_sol sol.choose_spec
  exact Offers.execute g.z f _ prices (g.enough ok) (g.capacity f false board ok)
    (g.capacity f true board ok) (g.valid board) bill sol

def passes (c x : Nat) (A : Board) := g.protectedOK A c ∧ g.invoice f A≤x

theorem markov {F : Board → Nat} (w : Mean M B F y) (limit : L*y≤x) :
    L*total M (fun i => indicator (¬F (B i)≤x)) ≤ M := by
  have e : (x+1)*total M (fun i => indicator (¬F (B i)≤x)) ≤ M*y := by
    rw [←total_mul]
    refine Nat.le_trans (total_mono _ ?_) w
    intro i _
    by_cases z : F (B i)≤x
    · rw [no (fun h => h z),Nat.mul_zero];exact Nat.zero_le _
    rw [yes z,Nat.mul_one];omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<x+1 by omega)
  rw [Nat.mul_left_comm _ L]
  refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [Nat.mul_left_comm L M,Nat.mul_comm (x+1)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem legal_filter (roster : Roster (Regular n) M B) (hn : 5≤n)
    {F : Board → Nat} (upper : L*total M (fun i => F (B i)) ≤ x*M) :
    L*weighted n M B F≤(2*x)*readers n M B := by
  have fit : weighted n M B F≤total M (fun i => F (B i)) := by
    apply total_mono
    intro i _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (SampleFlux.accept_small n (B i)))
      (Nat.le_of_eq (Nat.one_mul _))
  refine Nat.le_trans (Nat.mul_le_mul_left _ fit) (Nat.le_trans upper ?_)
  have half : 2*readers n M B=M := SampleFlux.half_all hn roster
  rw [Nat.mul_comm 2 x,Nat.mul_assoc,half]
  exact Nat.le_refl _

theorem typical (roster : Roster (Regular n) M B) (hn : 5≤n)
    (ok : Margins n k R J W c t d) (dw : W≤D*D)
    (wide : L*checks k R J≤2^d) (limit : L*meanBill (s:=s) f n b R J W D≤x) :
    L*weighted n M B (fun A => indicator (¬g.passes f c x A)) ≤ 4*readers n M B := by
  refine legal_filter (x:=2) roster hn ?_
  have pair (P Q : Prop) : indicator (¬(P ∧ Q))≤indicator (¬P)+indicator (¬Q) := by
    by_cases z : P <;> by_cases q : Q <;> simp [z,q,indicator]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ (fun _ _ => pair _ _))) ?_
  rw [total_add,Nat.mul_add,Nat.two_mul M]
  exact Nat.add_le_add ((g.secure roster ok).discard wide) (markov (g.invoice_fee f roster dw) limit)

#print axioms direct
#print axioms typical
end Ticket.Guide
