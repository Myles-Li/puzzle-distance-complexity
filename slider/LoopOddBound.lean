-- SPDX-License-Identifier: MIT
import LoopOddMinimum

/-!
奇数阶 Loopover 的任意双表。计数对象是逐格印出的有限标签序列。
若每个补全都可达，则这些补全恰组成一个布尔立方体，并且每位至少三格。
-/
namespace LoopLock.Odd
open Choice PuzzleLogic SwitchCost
variable {n : Int} {P Q U V T : Board}

def printTable (n : Int) (T : Board) : List Cell :=
  (cells n.toNat n.toNat).map T

def Completions (n : Int) (U V : Board) (l : List Cell) :=
  ∃ T, Both n U V T ∧ printTable n T=l

theorem print_length (n : Int) (T : Board) :
    (printTable n T).length=n.toNat*n.toNat := by
  rw [printTable,List.length_map,length_cells]

theorem print_eq : printTable n P=printTable n Q ↔ Agrees n P Q := by
  have recEq (l : List Cell) : l.map P=l.map Q ↔ ∀ p, p∈l → P p=Q p := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.cons.injEq,ih]
      constructor
      · rintro ⟨e,t⟩ p m
        rcases List.mem_cons.mp m with h|h
        · exact h.symm ▸ e
        exact t _ h
      intro all
      exact ⟨all _ (List.mem_cons_self _ _),fun p m => all _ (List.mem_cons.mpr (.inr m))⟩
  simp only [printTable,recEq,mem_board,Agrees]

theorem capacity (pos : 0<n) (odd : n%2=1) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → Possible n A) :
    ∃ m, 3*m≤ThreeWay.differences n U V ∧
      ∃ draw : Bits m → List Cell, Cube draw (Completions n U V) := by
  have cov : Covers (active n U V) (extend n U) (extend n V) :=
    fun _ e => (active_iff u v).mpr e
  obtain ⟨m,t,d,bij⟩ := classify (extended_perm u) _ _ (Nat.le_refl _)
    (extended_perm v) (all_even pos odd u v free) cov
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

theorem count_bound (pos : 0<n) (odd : n%2=1) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → Possible n A) :
    ∃ m, 3*m≤ThreeWay.differences n U V ∧ Number (Completions n U V) (2^m) := by
  obtain ⟨m,size,_,c⟩ := capacity pos odd u v free
  exact ⟨m,size,c.countAll⟩

theorem minimum (pos : 0<n) (odd : n%2=1) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → Possible n A)
    {k : Nat} (number : Number (Completions n U V) (2^k)) :
    3*k≤ThreeWay.differences n U V := by
  obtain ⟨m,size,t⟩ := count_bound pos odd u v free
  have e := number.unique t
  by_cases h : k≤m
  · omega
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (show m+1≤k by omega)
  have one := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.zero_le m)
  rw [Nat.pow_succ] at le
  rw [Nat.pow_zero] at one
  omega

#print axioms print_eq
#print axioms capacity
#print axioms count_bound
#print axioms minimum

end LoopLock.Odd
