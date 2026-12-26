-- SPDX-License-Identifier: MIT
import GridRelay

/-!
对固定外层输入同时问 q 个存在问题。费用位为零表示声称有见证。
任一最小费用记录必逐位诚实。后处理为每组输入和声称给出唯一输出位。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m q a r : Nat}

abbrev ListOf (m q a : Nat) := Fin q → Statement m (Fin a)
abbrev Seals (q a r : Nat) := (Fin q → Bits a) × Bits r

def Honest (t : ListOf m q a) (x : Bits m) (u : Bits q) :=
  ∀ i, u i=false ↔ ∃ y, Holds (t i) x y

def Determined (m q r : Nat) (f : Source m q r) :=
  (∀ x u, ∃ b y, check (m:=m) (q:=q) f x u b y) ∧
  ∀ x u b y i z, check (m:=m) (q:=q) f x u b y →
    check (m:=m) (q:=q) f x u i z → b=i

def Report (t : ListOf m q a) (f : Source m q r) : Data m q (Seals q a r) :=
  fun x u b w => (∀ i, u i=true ∨ Holds (t i) x (w.1 i)) ∧ check f x u b w.2

def Outcome (t : ListOf m q a) (f : Source m q r) (x : Bits m) :=
  ∃ u, Honest t x u ∧ ∃ y, check f x u true y

theorem honest_one (t : ListOf m q a) (x : Bits m) {u v : Bits q}
    (h : Honest t x u) (k : Honest t x v) : u=v := by
  funext i
  have cmp := (h i).trans (k i).symm
  cases e : u i <;> cases d : v i <;> simp_all only [Bool.true_eq_false,iff_false,iff_true,
    not_true_eq_false,not_false_eq_true]

theorem recording (t : ListOf m q a) (f : Source m q r) (ok : Determined m q r f) (x : Bits m) :
    ∃ u b w, Honest t x u ∧ Report t f x u b w := by
  letI := Classical.propDecidable
  let u := fun i => decide (¬∃ y, Holds (t i) x y)
  have h : Honest t x u := by intro i; simp [u]
  have witness (i : Fin q) : ∃ y, u i=true ∨ Holds (t i) x y := by
    cases e : u i with
    | true => exact ⟨zeros a,.inl rfl⟩
    | false =>
      obtain ⟨y,g⟩ := (h i).mp e
      exact ⟨y,.inr g⟩
  obtain ⟨b,y,v⟩ := ok.1 x u
  exact ⟨u,b,(fun i => Classical.choose (witness i),y),h,
    fun i => Classical.choose_spec (witness i),v⟩

theorem cost_sum (u : Bits q) : cost u = total q (fun i => (u i).toNat) := by
  unfold cost distance SwitchCost.count
  apply congrArg (total q)
  funext i
  simp [miss,zeros]

theorem same_fee {u v : Bits q} (small : ∀ i, u i=true → v i=true)
    (costly : cost v ≤ cost u) : u=v := by
  let gap := fun i => (miss u v i).toNat
  have spread : (fun i => (v i).toNat) = fun i => (u i).toNat + gap i := by
    funext i
    simp only [gap,miss]
    have hi := small i
    cases h : u i <;> cases g : v i <;> try rfl
    exact False.elim (Bool.false_ne_true (g.symm.trans (hi h)))
  rw [cost_sum,cost_sum,spread,total_add] at costly
  have up : total q (fun i => (u i).toNat) + total q gap ≤ total q (fun i => (u i).toNat) := costly
  exact ham_zero.mp (show total q gap = 0 by omega)

#print axioms honest_one
#print axioms recording
#print axioms same_fee

theorem report_correct (t : ListOf m q a) (f : Source m q r) (ok : Determined m q r f) :
    Decides (Report t f) (Outcome t f) := by
  constructor
  · intro x
    obtain ⟨u,b,w,_,yes⟩ := recording t f ok x
    exact ⟨u,b,w,yes⟩
  intro x u b w good minimal
  obtain ⟨v,i,z,truth,ref⟩ := recording t f ok x
  have point (j : Fin q) (missed : v j=true) : u j=true := by
    rcases good.1 j with yes|valid
    · exact yes
    exact False.elim (Bool.false_ne_true (((truth j).mpr ⟨_,valid⟩).symm.trans missed))
  have eq : v=u := same_fee point (minimal _ _ _ ref)
  subst v
  constructor
  · intro yes
    subst b
    exact ⟨_,truth,_,good.2⟩
  rintro ⟨v,h,y,proved⟩
  have equal := honest_one t x truth h
  subst v
  exact ok.2 _ _ _ _ _ _ good.2 proved

#print axioms report_correct

end Grid.Census
