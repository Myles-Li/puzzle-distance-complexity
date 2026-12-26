/-
SPDX-License-Identifier: MIT
以强制爬山反复执行单轮搜索直到目标。真实路径、总步数、实际展开次数和分轮数分开。
跨轮重新展开的同一盘重复计入总数，固定一轮内不得重复。
-/
import EscapeSweep
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
open Geo.Basin.Breadth
namespace Geo.Basin.EHC
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {C : Log n} {early : Bool} {steps cost rounds : Nat}

structure Phase (early : Bool) (x y : Normal n) (k : Nat) (C : Log n) : Prop where
  log : Sweep early x [] C
  success : Stop early x C y k

theorem solves_next (ok : Solvable n x) (p : Walk (RealEdge n) x k y) : Solvable n y := by
  obtain ⟨full,_,solution⟩ := ok
  exact ⟨walk_full full p,_,(reverse_path p).join solution⟩

theorem possible (early : Bool) (size : 5≤n) (ok : Solvable n x) (diff : x≠rowGoal n) :
    ∃ y k C, Phase early x y k C := by
  obtain ⟨_,first,_⟩ := Exit.all size ok diff
  obtain ⟨C,y,k,p,done⟩ := Sweep.complete (early:=early) (.stay (C:=[])) first
  exact ⟨y,k,C,p,done⟩

theorem Phase.result (p : Phase early x y k C) (size : 5≤n) (ok : Solvable n x) :
    Walk (RealEdge n) x k y ∧ Solvable n y ∧ score n y+1=score n x ∧ k≤67596*n ∧
      C.length≤4^(67596*n+1) := by
  have diff : x≠rowGoal n := by
    have less := p.success.2.1
    intro eq
    rw [eq,zero_score] at less
    omega
  obtain ⟨r,first,_,short⟩ := Exit.all size ok diff
  obtain ⟨path,eq,decrease⟩ := p.log.result first p.success
  have price := Nat.le_trans (p.log.bound first) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ short))
  exact ⟨path,solves_next ok path,decrease,by omega,price⟩

-- 返回一个实际的首轮日志，足以证明全程去重以后的状态数下界。
theorem Phase.witness {R h : Nat} (p : Phase early x y k C) (size : 5≤n)
    (high : n≤2*R) (a : Trap n R h s x) :
    Distinct (boards C) ∧ 2^(n-1)≤C.length := by
  obtain ⟨r,first,long,_⟩ := worst size a
  have fits : room n (n-1) x.2 := by rw [a.corner]; simp [room]; omega
  have avail (i : Fin (2^(n-1))) : word (n-1) i.val x ∈ boards C :=
    p.log.covers first p.success (written a.solvable.1 fits _) (by omega)
  have loc (i) := List.get_of_mem (avail i)
  let f := fun i => Classical.choose (loc i)
  have get (i) : (boards C).get (f i)=word (n-1) i.val x := Classical.choose_spec (loc i)
  have amount : 2^(n-1)≤(boards C).length := by
    apply Ink.distinct_bound (fun i => (f i).val) (fun i => (f i).isLt)
    intro i j e
    have same : f i=f j := Fin.ext e
    exact Fin.ext (word_inj a.solvable.1 fits i.isLt j.isLt
      ((get i).symm.trans ((congrArg (boards C).get same).trans (get j))))
  exact ⟨p.log.clean,by simpa [boards] using amount⟩

inductive Climb (early : Bool) : Normal n → Normal n → Nat → Nat → Nat → Prop where
  | stay (x : Normal n) : Climb early x x 0 0 0
  | push {x y z : Normal n} {k l u v : Nat} {C : Log n}
      (p : Phase early x y k C) (tail : Climb early y z l u v) :
      Climb early x z (k+l) (C.length+u) (v+1)

theorem Climb.join (p : Climb early x y k l r) (q : Climb early y z steps cost rounds) :
    Climb early x z (k+steps) (l+cost) (r+rounds) := by
  induction p with
  | stay => simpa using q
  | push p _ ih =>
    rw [Nat.add_assoc,Nat.add_assoc,Nat.succ_add]
    exact .push p (ih q)

theorem Climb.result (p : Climb early x y steps cost rounds) (size : 5≤n)
    (ok : Solvable n x) :
    Walk (RealEdge n) x steps y ∧ Solvable n y ∧ score n y+rounds=score n x ∧
      steps≤rounds*(67596*n) ∧ cost≤rounds*4^(67596*n+1) := by
  induction p with
  | stay => exact ⟨.root,ok,by omega,by omega,by omega⟩
  | push h _ ih =>
    obtain ⟨path,valid,delta,small,bound⟩ := h.result size ok
    obtain ⟨more,finish,count,length,price⟩ := ih valid
    rw [Nat.succ_mul _ (67596*n),Nat.succ_mul _ (4^(67596*n+1))]
    exact ⟨path.join more,finish,by omega,
      by rw [Nat.add_comm]; exact Nat.add_le_add length small,
      by rw [Nat.add_comm]; exact Nat.add_le_add price bound⟩

theorem solve (early : Bool) (size : 5≤n) (ok : Solvable n x) :
    ∃ steps cost rounds, Climb early x (rowGoal n) steps cost rounds := by
  generalize value : score n x=h
  induction h using Nat.strongInductionOn generalizing x with
  | ind h ih =>
    by_cases done : x=rowGoal n
    · subst x
      exact ⟨0,0,0,.stay _⟩
    obtain ⟨y,k,C,p⟩ := possible early size ok done
    obtain ⟨_,good,one,_⟩ := p.result size ok
    obtain ⟨_,_,_,tail⟩ := ih (score n y) (by omega) good rfl
    exact ⟨_,_,_,.push p tail⟩

#print axioms Climb.result
#print axioms solve
#print axioms Phase.witness
end Geo.Basin.EHC
