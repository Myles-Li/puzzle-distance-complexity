-- SPDX-License-Identifier: MIT
import LoopEqualSigns

/-!
任意边长上的二表活动格界。同一奇偶性的解存在即可，
无须限定这些证书是最短解。特别包括全部最短代价都在 K 和 K+2 中的情形。
-/
namespace LoopLock.Odd
open PuzzleLogic SwitchCost Choice SlideCore.Finishing
variable {n : Int} {U V T : Board} {k : Nat}

theorem uniform_capacity {s : Bool} (u : BoardPerm n U) (v : BoardPerm n V)
    (uniform : ∀ A, Both n U V A → parity n A=s) :
    ∃ m, 3*m≤ThreeWay.differences n U V ∧
      ∃ draw : Bits m → List Cell, Cube draw (Completions n U V) := by
  have cov : Covers (active n U V) (extend n U) (extend n V) :=
    fun _ e => (active_iff u v).mpr e
  have all (A) (f : Filled (extend n U) (extend n V) A) :
      On (region n) A ∧ sign (region n) A=s := by
    have good := supported n (restrict A)
    have ok := uniform _ (restrict_ok u v f)
    unfold parity at ok
    rw [normalized f] at good ok
    exact ⟨good,ok⟩
  obtain ⟨m,t,d,bij⟩ := classify_sign (extended_perm u) (extended_perm v) all cov
  rw [active_length] at t
  refine ⟨m,t,fun x => printTable n (restrict (d x)),?_,?_,?_⟩
  · intro x y e
    apply bij.one
    have a := extend_agree (print_eq.mp e)
    rw [normalized (bij.ok x),normalized (bij.ok y)] at a
    exact a
  · intro x
    exact ⟨_,restrict_ok u v (bij.ok x),rfl⟩
  rintro l ⟨A,a,rfl⟩
  obtain ⟨x,hx⟩ := bij.onto _ (ext_ok a)
  refine ⟨x,print_eq.mpr ?_⟩
  intro p hp
  rw [restrict,hx,inject _ hp,back (a.1.valid _ hp)]

theorem uniform_minimum {s : Bool} (u : BoardPerm n U) (v : BoardPerm n V)
    (uniform : ∀ A, Both n U V A → parity n A=s)
    {m : Nat} (num : Number (Completions n U V) (2^m)) :
    3*m≤ThreeWay.differences n U V := by
  obtain ⟨h,limit,_,c⟩ := uniform_capacity u v uniform
  have e := num.unique c.countAll
  by_cases le : m≤h
  · omega
  have lb := Nat.pow_le_pow_right (n:=2) (by decide) (show h+1≤m by omega)
  have one := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.zero_le h)
  rw [Nat.pow_succ] at lb
  rw [Nat.pow_zero] at one
  omega

theorem same_parity_bound (pos : 0<n) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → HasParity n k A) :
    ∃ m, 3*m≤ThreeWay.differences n U V ∧ Number (Completions n U V) (2^m) := by
  obtain ⟨m,lim,_,c⟩ := uniform_capacity u v (fun _ a => common_sign pos (free _ a))
  exact ⟨m,lim,c.countAll⟩

theorem same_parity_minimum (pos : 0<n) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → HasParity n k A)
    {m : Nat} (num : Number (Completions n U V) (2^m)) :
    3*m≤ThreeWay.differences n U V :=
  uniform_minimum u v (fun _ a => common_sign pos (free _ a)) num

theorem two_lengths_minimum (pos : 0<n) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → TwoLengths n k A)
    {m : Nat} (num : Number (Completions n U V) (2^m)) :
    3*m≤ThreeWay.differences n U V :=
  uniform_minimum u v (fun _ a => two_sign pos (free _ a)) num

#print axioms uniform_capacity
#print axioms uniform_minimum
#print axioms same_parity_bound
#print axioms same_parity_minimum
#print axioms two_lengths_minimum

end LoopLock.Odd
