-- 原盘空格均匀时的严格均值及逐盘二分之五次余项上界给出的平均推论。
import sparse.BoardDistances
import models.FreightFinal
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift
variable {M n k : Nat} {A : Nat → Board} {B : Board} {p : Cell}

def rawMD (n : Nat) (B : Board) := Whole n (fun x => nonBlank n x (B x))

theorem legal_md (s : SlideCore.Solvable n B p) : rawMD n B=md n B p := by
  obtain ⟨_,w⟩ := s
  have r := reached w
  apply total_change
  intro j _
  have e : B (Freight.square n j) = corner n ↔ Freight.square n j=p :=
    ⟨fun a => r.1 (a.trans r.2.2.symm),fun a => by rw [a,r.2.2]⟩
  dsimp only [nonBlank]
  simp only [e]

noncomputable def weighted (n M : Nat) (A : Nat → Board) (f : Board → Nat) :=
  total M (fun a => accept n (A a) * f (A a))

theorem initial_mean (hn : 5≤n) (r : Roster (Regular n) M A) :
    (n*n)*weighted n M A (rawMD n)=readers n M A*cellsSum n := by
  have h := total_change (n*n) (fun i hi =>
    marginal hn r (square_inside hi) (nonBlank n (Freight.square n i)))
  rw [total_mul,total_mul] at h
  rw [transpose (n*n) M (fun i a => accept n (A a) *
    nonBlank n (Freight.square n i) (A a (Freight.square n i)))] at h
  refine Eq.trans ?_ h
  apply congrArg (fun m => n*n*m)
  apply total_change
  intro a _
  rw [total_mul]
  rfl

theorem expected_MD (hn : 5≤n) (r : Roster (Regular n) M A) :
    3*weighted n M A (rawMD n) + readers n M A * (2*n+3*(n-1)) =
    readers n M A * (2*(n^3)) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<n*n from Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_add,Nat.mul_left_comm _ 3,initial_mean hn r,Nat.mul_left_comm 3 _,
    Nat.mul_left_comm (n*n) (readers n M A),Nat.mul_left_comm (n*n) (readers n M A),
    ←Nat.mul_add,dist_exact hn]

theorem has_best (h : wins n B) : ∃ k, ∃ p, Best n B p k := by
  obtain ⟨p,m,r⟩ := h
  obtain ⟨t,u⟩ := exists_best r
  exact ⟨_,_,u⟩

noncomputable def opt (n : Nat) (B : Board) := by
  let _ := Classical.propDecidable (wins n B)
  exact if h : wins n B then (has_best h).choose else 0

theorem opt_spec (h : wins n B) : ∃ p, Best n B p (opt n B) := by
  unfold opt
  rw [dif_pos h]
  exact (has_best h).choose_spec

theorem opt_le (w : Run n B id p (corner n) k) : opt n B ≤ k := by
  obtain ⟨x,h⟩ := opt_spec (n:=n) (B:=B) ⟨p,k,w⟩
  have eq : x=p := (reached w).1 ((reached h.1).2.2.trans (reached w).2.2.symm)
  subst x
  exact h.2 _ w

theorem weighted_limit {X Y : Board → Nat}
    (e : ∀ B, wins n B → X B ≤ Y B) :
    weighted n M A X ≤ weighted n M A Y := by
  apply total_mono
  intro a _
  by_cases h : wins n (A a)
  · exact Nat.mul_le_mul_left _ (e _ h)
  simp [accept,h]

theorem legal_sum (n M : Nat) (A : Nat → Board) (f : Board → Nat) (k : Nat) :
    weighted n M A (fun B => f B + k) = weighted n M A f + readers n M A * k := by
  unfold weighted readers
  simp only [Nat.mul_add,total_add]
  rw [Nat.mul_comm (total _ _) k,←total_mul]
  exact congrArg (fun m => total M (fun i => accept n (A i)*f (A i)) + m)
    (total_change M (fun i _ => Nat.mul_comm _ _))

theorem mean_optimum (hn : 5≤n) (r : Roster (Regular n) M A) (rt : Root n k) :
    readers n M A * (2*(n^3)) ≤
      3*weighted n M A (opt n) + readers n M A * (2*n+3*(n-1)) ∧
    3*weighted n M A (opt n) + readers n M A * (2*n+3*(n-1)) ≤
      readers n M A * (2*(n^3) + 3*(K*(n*n*k))) := by
  have low : weighted n M A (rawMD n) ≤ weighted n M A (opt n) := by
    apply weighted_limit
    intro B solved
    obtain ⟨p,best⟩ := opt_spec solved
    rw [legal_md (p:=p) ⟨_,best.1⟩]
    exact md_lower best.1
  have high : weighted n M A (opt n) ≤ weighted n M A (fun B => rawMD n B + K*(n*n*k)) := by
    apply weighted_limit
    rintro B ⟨p,s⟩
    rw [legal_md s]
    exact opt_le (square_bound hn rt s)
  rw [legal_sum] at high
  change weighted n M A (opt n) ≤ weighted n M A (rawMD n) + _ at high
  rw [Nat.mul_add (readers n M A) (2*(n^3)),Nat.mul_left_comm (readers n M A) 3]
  have avg := expected_MD hn r
  omega

#print axioms expected_MD
#print axioms mean_optimum
end SampleFlux
