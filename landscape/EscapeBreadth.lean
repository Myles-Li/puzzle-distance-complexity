/-
SPDX-License-Identifier: MIT
在可解非目标盘上，任何分层广度优先搜索均可终止，展开数至多 4^(67596n)。
在共同起点导出的每个极小盘上，从生成时即停也至少展开 2^(n-1) 个不同盘。
-/
import EscapeQueue
import EscapeBranch
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
namespace Geo.Basin.Breadth
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {C D E : Log n}

theorem prefer (a : Pending s C x k) : ∃ y l, Pick s C y l := by
  induction k using Nat.strongInductionOn generalizing x with
  | ind k ih =>
    by_cases closer : ∃ z j, Pending s C z j ∧ j<k
    · obtain ⟨z,j,m,e⟩ := closer
      exact ih j e m
    exact ⟨x,k,a,fun z j h => Nat.le_of_not_lt fun e => closer ⟨z,j,h,e⟩⟩

theorem complete (first : First n s r) (p : Run s [] C) :
    ∃ D, Run s C D ∧ Done s D := by
  generalize bound : 4^r-C.length=d
  induction d using Nat.strongInductionOn generalizing C with
  | ind d ih =>
    by_cases halt : Done s C
    · exact ⟨C,.stay,halt⟩
    obtain ⟨_,_,h,_⟩ := frontier p halt first
    obtain ⟨y,l,pick⟩ := prefer h
    have q := p.push halt pick
    have small := q.bound first
    rw [List.length_cons] at small
    have less : 4^r-((y,l)::C).length<d := by rw [List.length_cons];omega
    obtain ⟨D,a,endp⟩ := ih _ less q rfl
    exact ⟨D,(Run.push Run.stay halt pick).join a,endp⟩

theorem Run.large (p : Run x [] C) (first : First n x r) (done : Done x C)
    (ok : Filled n x) (corner : x.2=(1,1)) (small : n<r) : 2^(n-1)≤C.length := by
  have fits : room n (n-1) x.2 := by
    have inside := ok.1.blank
    simp only [InBoard,room] at *
    rw [corner] at *
    simp only at *
    omega
  have positive : 0<n := by
    have cell := ok.1.blank
    unfold InBoard at cell
    omega
  have avail (i : Fin (2^(n-1))) : word (n-1) i.val x ∈ boards C :=
    p.covers first done (written ok fits _) (by omega)
  have loc (i) := List.get_of_mem (avail i)
  let f := fun i => Classical.choose (loc i)
  have get (i) : (boards C).get (f i)=word (n-1) i.val x := Classical.choose_spec (loc i)
  have amount : 2^(n-1)≤(boards C).length := by
    apply Ink.distinct_bound (fun i => (f i).val) (fun i => (f i).isLt)
    intro i j e
    have same : f i=f j := Fin.ext e
    exact Fin.ext (word_inj ok fits i.isLt j.isLt
      ((get i).symm.trans ((congrArg (boards C).get same).trans (get j))))
  simpa [boards] using amount

def Cost (x : Normal n) (lo hi : Nat) :=
  (∀ C, Run x [] C → ∃ D, Run x C D ∧ Done x D) ∧
  (∀ C, Run x [] C → C.length≤hi) ∧
  (∀ C, Run x [] C → Done x C → lo≤C.length)

theorem universal (size : 5≤n) (ok : Solvable n x) (diff : x≠rowGoal n) :
    Cost x 0 (4^(67596*n)) := by
  obtain ⟨r,first,_,limit⟩ := Exit.all size ok diff
  exact ⟨fun _ p => complete first p,fun _ p => Nat.le_trans (p.bound first)
    (Nat.pow_le_pow_right (by decide) limit),fun _ _ _ => Nat.zero_le _⟩

theorem hard {R d : Nat} (size : 5≤n) (big : n≤2*R) (a : Trap n R d s x) :
    Cost x (2^(n-1)) (4^(5984*n)) := by
  obtain ⟨r,first,long,limit⟩ := worst size a
  exact ⟨fun _ p => complete first p,fun _ p => Nat.le_trans (p.bound first)
    (Nat.pow_le_pow_right (by decide) limit),
    fun _ p done => p.large first done a.solvable.1 a.corner (by omega)⟩

#print axioms complete
#print axioms universal
#print axioms hard
end Geo.Basin.Breadth
