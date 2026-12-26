-- 静态运输表和有限统计检验的接合。把仍需构造证书的那一项明确保留在前提中。
import sparse.BoardTrials
import sparse.RatedStatic
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift
variable {M n k l : Nat} {A : Nat → Board} {B : Board}

inductive Certified (n : Nat) (B : Board) (d : Nat) : Prop where
  | via {N H V : Nat} {safe : Cell → Prop} {sh sv : RatedLine.Spec} {dh dv ext rounding : Nat → Nat}
      {G : Nat → Rated.Stage} {U T F : Nat → Cell}
      (t : Rated.Blueprint n N H V safe sh dh sv dv G ext rounding U T)
      (cornered : (G 0).blank 0=corner n)
      (src : ExactShift.Good n N F)
      (clear : ∀ j, j<N → B (F j)≠corner n)
      (cost : Rated.markCost N B F U T + t.overhead ≤ d) : Certified n B d

theorem Certified.solve {d : Nat} {p : Cell} (c : Certified n B d) (sol : SlideCore.Solvable n B p) :
    Run n B id p (corner n) (rawMD n B+9000000*d) := by
  cases c with
  | via t u src clear cost =>
    rw [legal_md sol]
    obtain ⟨_,w⟩ := sol
    have h := w
    rw [←u] at h
    have z := Rated.appointment t src (p:=p) (A:=B) (by
      rintro ⟨j,hj,e⟩
      exact clear _ hj (e.symm ▸ (reached w).2.2)) h
    rw [u] at z
    exact z.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _)

def Trials.covers (t : Trials n k) (d : Nat) :=
  ∀ B, wins n B → t.valid B → Certified n B d

theorem accept_small (n : Nat) (B : Board) : accept n B ≤ 1 := by
  unfold accept;split <;> simp

theorem Trials.missing (t : Trials n k) (r : Roster (Regular n) M A) (hn : 5≤n)
    (factor : Nat) (count : factor*t.checks ≤ 2^k) (budget : factor*t.risk ≤ t.limit) :
    factor * weighted n M A t.bad ≤ 4*readers n M A := by
  have a : weighted n M A t.bad ≤ total M (fun i => t.bad (A i)) := by
    apply total_mono
    intro i _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (accept_small n (A i))) (Nat.le_of_eq (Nat.one_mul _))
  have y := Nat.le_trans (Nat.mul_le_mul_left factor a) (t.missed r factor count budget)
  have w : 2 * readers n M A = M := half_all hn r
  omega

noncomputable def exceeds (n d : Nat) (B : Board) :=
  if rawMD n B + 9000000*d < opt n B then 1 else 0

theorem Trials.likely (t : Trials n k) (r : Roster (Regular n) M A) (hn : 5≤n)
    (factor : Nat) (count : factor*t.checks ≤ 2^k) (budget : factor*t.risk ≤ t.limit)
    (d : Nat) (cover : t.covers d) :
    factor * weighted n M A (exceeds n d) ≤ 4*readers n M A := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (weighted_limit ?_))
    (t.missing r hn factor count budget)
  intro B yes
  by_cases pass : t.valid B
  · obtain ⟨p,sol⟩ := yes
    have h := opt_le ((cover _ ⟨_,sol⟩ pass).solve sol)
    rw [exceeds,if_neg (Nat.not_lt_of_ge h)]
    exact Nat.zero_le _
  rw [Trials.bad,if_neg pass,exceeds]
  split <;> omega

theorem Trials.bound (t : Trials n k) (r : Roster (Regular n) M A) (hn : 5≤n)
    (factor : Nat) (count : factor*t.checks ≤ 2^k) (budget : factor*t.risk ≤ t.limit)
    (d : Nat) (cover : t.covers d) (rt : Root n l)
    (reserve : Nat) (tail : K*(n*n*l)≤factor*reserve) :
    weighted n M A (opt n) ≤ weighted n M A (rawMD n) +
      readers n M A * (9000000*d + 4*reserve) := by
  let Y := fun B => rawMD n B + 9000000*d + (reserve*factor)*t.bad B
  have e : weighted n M A (opt n) ≤ weighted n M A Y := by
    apply weighted_limit
    rintro B ⟨p,sol⟩
    by_cases ok : t.valid B
    · exact Nat.le_trans (opt_le ((cover _ ⟨_,sol⟩ ok).solve sol)) (Nat.le_add_right _ _)
    have w := opt_le (Freight.square_bound hn rt sol)
    dsimp only [Y,Trials.bad]
    rw [if_neg ok,Nat.mul_one,legal_md sol,Nat.mul_comm reserve]
    omega
  have y : weighted n M A Y = weighted n M A (fun B => rawMD n B + 9000000*d) +
      reserve*(factor*weighted n M A t.bad) := by
    unfold weighted
    rw [←Nat.mul_assoc reserve,←total_mul,←total_add]
    apply total_change
    intro i _
    dsimp only [Y]
    rw [Nat.mul_add _ (_+_),Nat.mul_left_comm _ (reserve*factor)]
  rw [y,legal_sum n M A (rawMD n)] at e
  have high := Nat.mul_le_mul_left reserve (t.missing r hn factor count budget)
  rw [Nat.mul_comm reserve (4*_ ),Nat.mul_assoc,Nat.mul_comm 4 (readers n M A*reserve),
      Nat.mul_assoc] at high
  rw [Nat.mul_add,Nat.mul_comm 4]
  omega

#print axioms Certified.solve
#print axioms Trials.likely
#print axioms Trials.bound
end SampleFlux
