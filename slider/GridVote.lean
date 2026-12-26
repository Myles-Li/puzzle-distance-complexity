-- SPDX-License-Identifier: MIT
import GridRegister

/-!
把全部并行存在问题、后处理和根方向都写进实际公式。
额外见证只用各问题的逐项见证，主值为外层位对实盘的一一计数。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m q a r : Nat}

abbrev Slots (q a r : Nat) := a*q+r
abbrev Link (m q a r : Nat) := PuzzleLogic.Raw (m+q) (Slots q a r)

def save (w : Seals q a r) : Bits (Slots q a r) := cat (flatten a q w.1) w.2
def load (q a r : Nat) (s : Bits (Slots q a r)) : Seals q a r :=
  (unflatten a q (headPart (a*q) r s),tailPart (a*q) r s)

theorem load_save (w : Seals q a r) : load q a r (save w) = w := by
  simp only [load,save,cat_head,cat_tail,unflat_flat]

theorem save_load (q a r : Nat) (s : Bits (Slots q a r)) : save (load q a r s)=s := by
  simp only [save,load,flat_unflat,cat_both]

def expose (m q a r : Nat) (i : Fin q) : Sum (Fin m) (Fin a) → Link m q a r
  | .inl j => some (.inl (leftIdx q j))
  | .inr j => some (.inr (leftIdx r (component a q i j)))

def finalWire (m q a r : Nat) : PuzzleLogic.Raw (m+q) r → Link m q a r
  | none => none
  | some (.inl i) => some (.inl i)
  | some (.inr j) => some (.inr (rightIdx (a*q) j))

def combined (t : ListOf m q a) (f : Source m q r) : Source m q (Slots q a r) :=
  yes (each (fun i => either (atom (some (.inl (rightIdx m i))))
    ((t i).rename (expose m q a r i)))) (f.rename (finalWire m q a r))

theorem length (t : ListOf m q a) (f : Source m q r) (k : Nat)
    (bound : ∀ i, (t i).size ≤ k) :
    (combined t f).size ≤ q*(k+3)+f.size+2 := by
  unfold combined yes
  rw [size,rename_size]
  have le := each_size (k:=k+2)
    (fun i => either (atom (some (.inl (rightIdx m i)))) ((t i).rename (expose m q a r i)))
    (fun i => by simp only [either,size,rename_size];have := bound i; omega)
  rw [Nat.add_assoc k 2 1,show 2+1=3 by rfl] at le
  omega

theorem combined_eval (t : ListOf m q a) (f : Source m q r) (x : Bits m)
    (u : Bits q) (b : Bool) (w : Seals q a r) :
    check (combined t f) x u b (save w) ↔ Report t f x u b w := by
  let e := rawInput b (cat x u) (save w)
  have posts : (fun j => e (finalWire m q a r j)) = rawInput b (cat x u) w.2 := by
    funext j
    rcases j with _|⟨j|j⟩
    · rfl
    · rfl
    simp only [e,finalWire,rawInput,Logic.put,save,rightVal,catR]
  have tests (i : Fin q) : (fun j => e (expose m q a r i j)) = labels x (w.1 i) := by
    funext j
    cases j with
    | inl k => simp only [e,expose,rawInput,Logic.put,leftVal,catL]
    | inr k =>
      simp only [e,expose,rawInput,Logic.put,save,rightVal,catL,←component_read,unflat_flat]
  have claim (i : Fin q) : e (some (.inl (rightIdx m i)))=u i := catR _ _ _
  change eval e (combined t f) = true ↔ _
  simp only [combined,eval_yes,Bool.and_eq_true,each_eval,eval_either,Bool.or_eq_true,eval_atom,
    claim,rename_eval,tests,posts,Report,Holds,check,Directed]

#print axioms save_load
#print axioms combined_eval
#print axioms length

theorem computed (t : ListOf m q a) (f : Source m q r) (ok : Determined m q r f) :
    Decides (check (m:=m) (q:=q) (combined t f)) (Outcome t f) := by
  have spec := report_correct t f ok
  constructor
  · intro x
    obtain ⟨u,b,w,yes⟩ := spec.live x
    exact ⟨u,b,save w,(combined_eval _ _ _ _ _ _).mpr yes⟩
  intro x u b y valid optimum
  have good : Report t f x u b (load q a r y) :=
    (combined_eval _ _ _ _ _ _).mp (by rw [save_load]; exact valid)
  exact spec.right _ _ _ _ good
    (fun v i z hit => optimum _ _ _ ((combined_eval _ _ _ _ _ _).mpr hit))

def panel (t : ListOf m q a) (f : Source m q r) := offer m q _ (combined t f)

theorem compiled (t : ListOf m q a) (f : Source m q r) (ok : Determined m q r f) :
    let d := panel t f
    d.Legal (width m q) ∧
    d.n ≤ extent (width m q+q) (Paper m (Slots q a r)) (relay m q _ (combined t f)).size ∧
    (∀ A, d.fill A → ∃ i, Via d.blank A i ∧ Must d.blank A i) ∧
    (∀ k, (tally d Via k ↔ Number (Outcome t f) k) ∧
      (tally d Must k ↔ Number (Outcome t f) k)) :=
  issue (combined t f) (computed t f ok)

#print axioms computed
#print axioms panel
#print axioms compiled

end Grid.Census
