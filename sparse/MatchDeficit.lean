-- 每个结点恰好留下其原始正超额，不受其它层的保护或二次匹配影响。
import sparse.MatchImprove
namespace MultiMatch
open SharedLine Freight
variable {M k i j x y t u v z m : Nat} {a : Perm M} {T : Tree M k}

def overflow (T : Tree M k) (i z : Nat) :=
  total M (request T i z) - total M (places T i z)
def leftovers (T : Tree M k) (a : Perm M) (i z x : Nat) :=
  if T.label i x=z then miss T a i x else 0

theorem covered (T : Tree M k) (a : Perm M) (i z x : Nat) :
    request T i z x ≤ places T i z (a x) + leftovers T a i z x := by
  unfold request places leftovers miss
  by_cases eq : T.label i x=z
  · subst z
    simp only [if_true]
    by_cases same : T.label i x=T.seat i (a x)
    · simp [same]
    rw [if_neg same];omega
  simp [eq]

theorem Best.exact (w : Best T a) (ik : i≤k) (z : Nat) :
    total M (leftovers T a i z)=overflow T i z := by
  have le := total_mono M (fun x _ => covered T a i z x)
  rw [total_add,a.total_eq] at le
  by_cases empty : ∃ x, x<M ∧ T.label i x=z ∧ T.label i x≠T.seat i (a x)
  · obtain ⟨x,hx,rfl,xx⟩ := empty
    have eq : total M (request T i (T.label i x)) =
        total M (fun y => places T i (T.label i x) (a y) + leftovers T a i (T.label i x) y) := by
      apply total_change
      intro y hy
      unfold request places leftovers miss
      by_cases e : T.label i x=T.seat i (a y)
      · have yy := w.improve hx hy ik xx e
        simp [e,yy]
      rw [if_neg (Ne.symm e)]
      by_cases h : T.label i y=T.label i x
      · simp [h,e]
      simp [h]
    rw [total_add,a.total_eq] at eq
    unfold overflow
    rw [eq,Nat.add_sub_cancel_left]
  have eq : total M (leftovers T a i z)=0 := by
    refine Eq.trans (total_change _ ?_) (zero_total _)
    intro x hx
    by_cases e : T.label i x=z
    · have h : T.label i x=T.seat i (a x) := Classical.byContradiction
        (fun q => empty ⟨x,hx,e,q⟩)
      rw [leftovers,if_pos e,miss,if_pos h]
    rw [leftovers,if_neg e]
  rw [eq]
  rw [eq] at le
  change total M (request T i z) ≤ _ at le
  unfold overflow
  omega

def Labels (T : Tree M k) (i m : Nat) := ∀ x, x<M → T.label i x < m

theorem sum_bucket (T : Tree M k) (a : Perm M) (labels : Labels T i m) :
    total M (miss T a i)=total m (fun z => total M (leftovers T a i z)) := by
  rw [transpose]
  apply total_change
  intro x hx
  have e : (fun z => leftovers T a i z x) =
      (fun z => miss T a i x * (if z=T.label i x then 1 else 0)) := by
    funext z
    by_cases h : z=T.label i x
    · rw [h];simp [leftovers]
    simp [leftovers,h,Ne.symm h]
  rw [e,total_mul,one_cell,if_pos (labels x hx),Nat.mul_one]

theorem Best.paid (w : Best T a) (ik : i≤k) (labels : Labels T i m) :
    total M (miss T a i)=total m (overflow T i) := by
  rw [sum_bucket T a labels]
  apply total_change
  intro z _;exact w.exact ik z

theorem Best.fixed (w : Best T a) (ik : i≤k)
    (same : ∀ z, total M (request T i z)=total M (places T i z)) :
    ∀ x, x<M → T.label i x=T.seat i (a x) := by
  intro x hx
  have z := value_below (F:=leftovers T a i (T.label i x)) x hx
  rw [w.exact ik,overflow,same,Nat.sub_self,leftovers,if_pos rfl,miss] at z
  split at z
  · assumption
  omega

#print axioms Best.exact
#print axioms Best.paid
#print axioms Best.fixed
end MultiMatch
