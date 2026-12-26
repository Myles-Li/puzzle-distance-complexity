-- SPDX-License-Identifier: MIT
import RunCap
import SlideFinite

/-!
所有阶和任意目标空位的证书上界。小阶采用穷尽状态数的解析界。
复用标准目标角的编码，删去初态后对任意合法剩余路径归纳。
-/
namespace Physical.Sync
open PuzzleLogic SlideCore.Finishing

section Tiny
open SlideCore
variable {n k l : Nat} {x y b : SlideCore.Cell} {U V : SlideCore.Board}

theorem same_code (hn : 0 < n) (r : Run n U id x b k) (s : Run n V id y b l)
    (h : code n U = code n V) : U = V ∧ x = y := by
  obtain ⟨i,c,e⟩ := reached r
  obtain ⟨j,d,f⟩ := reached s
  have eq := code_equal hn i c j d _ (area_inside n) h
  have same : U = V := by
    funext t
    by_cases hit : SlideCore.inside n t
    · exact eq t ((amem _ _ _).mpr hit)
    have a : U t = t := Classical.byContradiction (fun bad => hit (c _ bad))
    exact a.trans (Classical.byContradiction (fun bad => hit (d _ (Ne.symm bad))))
  subst V
  exact ⟨rfl,i (e.trans f.symm)⟩

theorem omit_start (hn : 0 < n) (L : List Nat) (r : Run n U id x b k)
    (pool : ∀ V y t, t ≤ k → Run n V id y b t → code n V ∈ L) :
    ∃ t, t < L.length ∧ Run n U id x b t := by
  induction k generalizing L U x with
  | zero =>
    have hit := pool _ _ _ (Nat.le_refl _) r
    cases L with
    | nil => contradiction
    | cons => exact ⟨_,Nat.zero_lt_succ _,r⟩
  | succ k ih =>
    by_cases short : Run n U id x b k
    · exact ih L short (fun _ _ _ h => pool _ _ _ (by omega))
    have hit := pool _ _ _ (Nat.le_refl _) r
    have lower := (omit_len (code n U) L).2 hit
    have rest : ∀ V y t, t ≤ k → Run n V id y b t → code n V ∈ omit (code n U) L := by
      intro V y t le q
      apply List.mem_filter.mpr
      refine ⟨pool _ _ t (by omega) q,decide_eq_true ?_⟩
      intro eq
      obtain ⟨rfl,rfl⟩ := same_code hn q r eq
      exact short (q.weaken le)
    cases r with
    | stop a => exact False.elim (short (.stop a))
    | step a v e tail =>
      obtain ⟨t,lt,path⟩ := ih _ tail rest
      exact ⟨t+1,by omega,.step a v e path⟩

theorem finite_bound (hn : 0 < n) (r : Run n U id x b k) :
    Run n U id x b ((n*n)^(n*n)) := by
  obtain ⟨t,small,ok⟩ := omit_start hn (seqN ((n*n)^(n*n))) r (by
    intro V y t _ path
    obtain ⟨i,c,_⟩ := reached path
    have bound := code_fits i c _ (area_inside n)
    rw [area_length] at bound
    exact inSeq _ _ bound)
  rw [seqLen] at small
  exact ok.weaken (Nat.le_of_lt small)

def limit (n : Nat) := if 5 ≤ n then cap n else (n*n)^(n*n)

theorem uniform_bound (r : Run n U id x b k) : Run n U id x b (limit n) := by
  rw [limit]
  split
  · next h => exact run_bound h r
  exact finite_bound (Nat.lt_of_le_of_lt (Nat.zero_le _) r.src.1) r

theorem polynomial (n : Nat) : limit n ≤ 2^64*(n+1)^3 := by
  rw [limit]
  have pos : 1 ≤ (n+1)^3 := Nat.pow_pos (by omega)
  split
  · have side : n*n+1 ≤ (n+1)*(n+1) := by
      rw [Nat.mul_succ,Nat.succ_mul]
      omega
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 5984 ≤ 2^64)
      (Nat.le_succ n)) side
    change cap n ≤ 2^64*(n+1)*((n+1)*(n+1)) at bound
    rw [Nat.mul_assoc (2^64),Nat.mul_comm (n+1) ((n+1)*(n+1))] at bound
    rw [Nat.pow_succ (n+1) 2,Nat.pow_two]
    exact bound
  have le := Nat.mul_le_mul (by omega : n ≤ 4) (by omega : n ≤ 4)
  have num := Nat.le_trans (Nat.pow_le_pow_left le (n*n)) (Nat.pow_le_pow_right (by decide) le)
  exact Nat.le_trans num (by simpa using Nat.mul_le_mul_left (2^64) pos)

end Tiny

variable {n : Nat} {β p : Pos n} {A : Board n} {qs : List (Pos n)}

theorem small (h : Walk β A p qs id β) :
    ∃ ts, Walk β A p ts id β ∧ ts.length ≤ limit n := by
  have r := run h
  rw [extend_id] at r
  have bounded := uniform_bound r
  rw [← extend_id n] at bounded
  exact recover bounded (first h)

theorem all_caps (β : Pos n) : Cap (ordinary β) (limit n) ∧ Cap (physical β) (limit n) := by
  constructor
  · rintro A ⟨qs,p,path⟩
    obtain ⟨ts,new,len⟩ := small path
    exact ⟨ts,⟨p,new⟩,len⟩
  rintro A ⟨qs,path⟩
  exact small path

#print axioms uniform_bound
#print axioms polynomial
#print axioms all_caps

end Physical.Sync
