-- 单射清单上任意非负权重精确求和。两端至少一侧落在表外的标签最多两倍空槽。
import sparse.OfferLookup
namespace Ticket.Table
open SlideCore Freight SharedLine
variable {n N i j M : Nat} {p : Cell} {A : Board}
variable (t : Table n N)

noncomputable def weight (f : Nat → Nat) (p : Cell) := if t.find p<N then f (t.find p) else 0
noncomputable def outside (p : Cell) := if t.find p<N then 0 else 1
noncomputable def inactive (A : Board) (p : Cell) :=
  if t.find p<N ∧ t.find (A p)<N then 0 else 1

theorem one (f : Nat → Nat) (p : Cell) : t.weight f p =
    total N (fun i => if p=t.locate i then f i else 0) := by
  by_cases avail : t.find p<N
  · have e : total N (fun i => if p=t.locate i then f i else 0) =
        total N (fun i => f (t.find p) * if i=t.find p then 1 else 0) := by
      apply total_change
      intro i hi
      by_cases h : p=t.locate i
      · have same : t.find p=i := by rw [h,t.home hi]
        rw [same,if_pos h,if_pos rfl,Nat.mul_one]
      have neq : i≠t.find p := by
        intro same
        rw [same] at h
        exact h (t.inverse avail).symm
      rw [if_neg h,if_neg neq,Nat.mul_zero]
    rw [weight,if_pos avail,e,total_mul,one_cell,if_pos avail,Nat.mul_one]
  rw [weight,if_neg avail]
  refine Eq.trans (zero_total _).symm (total_change _ ?_)
  intro i hi
  rw [if_neg (show p≠t.locate i by intro h;apply avail;rw [h,t.home hi];exact hi)]

theorem totalWeight (f : Nat → Nat) : Whole n (t.weight f)=total N f := by
  unfold Whole
  simp only [t.one]
  rw [transpose (n*n) N (fun i x => if square n i=t.locate x then f x else 0)]
  exact total_change _ (fun i hi => ExactShift.whole_spot (t.ok.valid _ hi) _)

theorem outside_sum : Whole n t.outside=n*n-N := by
  have e : Whole n t.outside + Whole n (t.weight (fun _ => 1)) = n*n := by
    unfold Whole
    rw [←total_add]
    refine Eq.trans (total_change _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one])
    intro i _
    dsimp only [outside,weight];split <;>omega
  rw [t.totalWeight,total_const,Nat.mul_one] at e
  omega

theorem inactive_sum (board : IsBoard n A) : Whole n (t.inactive A)≤2*(n*n-N) := by
  have r : Whole n (t.inactive A)≤Whole n t.outside+Whole n (fun p => t.outside (A p)) := by
    unfold Whole
    rw [←total_add]
    apply total_mono
    intro i _
    dsimp only [inactive,outside]
    split <;>split <;>split <;>omega
  have u := map_whole board t.outside
  rw [t.outside_sum] at r u
  omega

#print axioms inactive_sum
end Ticket.Table
