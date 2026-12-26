-- SPDX-License-Identifier: MIT
-- 声明真必须给出见证，故任意合法的真位集合均为真实答案的子集。逐位罚值之和相等当且仅当答案诚实。
import TileAnswers
namespace TileNet.Answers
open PuzzleLogic AIG DirectedTRVB SwitchCost
variable {m a : Nat}

theorem monotone (f g : Fin m → Nat) (p : ∀ i, f i≤g i) :
    total m f≤total m g ∧ (total m g≤total m f → ∀ i, f i=g i) := by
  induction m with
  | zero => exact ⟨Nat.le_refl _,fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    have start := p 0
    obtain ⟨last,e⟩ := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => p i.succ)
    rw [total,total]
    refine ⟨by omega,?_⟩
    intro same i
    exact Fin.cases (by omega) (fun j => e (by omega) j) i

def ones (m : Nat) : Bits m := fun _ => true

def penalty (y : Bits m) := distance (ones m) y

theorem improve (x y : Bits m) (p : ∀ i, x i=true → y i=true) :
    penalty y≤penalty x ∧ (penalty x≤penalty y → x=y) := by
  have h (i : Fin m) : (miss (ones m) y i).toNat ≤ (miss (ones m) x i).toNat := by
    have s := p i
    cases h : x i <;> cases k : y i <;> simp [h,k,miss,ones] at s ⊢
  obtain ⟨small,e⟩ := monotone _ _ h
  refine ⟨small,?_⟩
  intro le
  funext i
  have k := e le i
  cases r : x i <;> cases s : y i <;> simp [r,s,miss,ones] at k ⊢

variable {q : Fin m → Form (Fin a)} {g : Form (Fin m)} {y : Bits m}
    {x : Input m a → Bool}

theorem cheapest (truthful : Honest q y) (ok : Accept q g x) :
    penalty y≤penalty (replies x) ∧ (penalty (replies x)≤penalty y → replies x=y) :=
  improve _ _ (fun i h => (truthful i).mpr ⟨_,ok.2 i h⟩)

#print axioms cheapest
end TileNet.Answers

