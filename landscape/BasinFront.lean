/-
SPDX-License-Identifier: MIT
全局贪心最佳优先。日志逆序记录已展开的不同盘。待选集合由起点及日志的所有实际邻盘
去掉已展开者得出。每一步可任选曼哈顿和最小者，目标一旦生成即停。
-/
import BasinMass
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Front
set_option maxHeartbeats 1150000
variable {n k R b m : Nat} {s x y z : Normal n} {C D E : List (Normal n)}

def Pending (s : Normal n) (C : List (Normal n)) (y : Normal n) :=
  y∉C ∧ (y=s ∨ ∃ x, x∈C ∧ RealEdge n x y)

def MinKey (s : Normal n) (C : List (Normal n)) (y : Normal n) :=
  Pending s C y ∧ ∀ z, Pending s C z → score n y≤score n z

def Done (s : Normal n) (C : List (Normal n)) := Pending s C (rowGoal n)

inductive Run (s : Normal n) (C : List (Normal n)) : List (Normal n) → Prop where
  | stay : Run s C C
  | push {D : List (Normal n)} {y : Normal n} (p : Run s C D) (more : ¬Done s D)
      (pick : MinKey s D y) : Run s C (y::D)

theorem Run.join (a : Run s C D) (q : Run s D E) : Run s C E := by
  induction q with
  | stay => exact a
  | push _ nd m ih => exact .push ih nd m

theorem Run.includes (a : Run s C D) (old : y∈C) : y∈D := by
  induction a with
  | stay => exact old
  | push _ _ _ ih => exact List.mem_cons.mpr (.inr ih)

theorem Run.clean (a : Run s [] D) : Distinct D ∧ rowGoal n∉D := by
  induction a with
  | stay => simp [Distinct]
  | @push D y _ nd m ih =>
    have ne : rowGoal n≠y := by
      intro eq
      subst y
      exact nd m.1
    exact ⟨⟨m.1.1,ih.1⟩,fun q => (List.mem_cons.mp q).elim ne ih.2⟩

theorem Pending.full (origin : Filled n s) (prior : ∀ z, z∈C → Filled n z)
    (a : Pending s C y) : Filled n y := by
  rcases a.2 with eq|⟨x,h,e⟩
  · exact eq.symm ▸ origin
  exact advance (prior _ h) e

theorem Run.full (a : Run s [] D) (origin : Filled n s) : ∀ z, z∈D → Filled n z := by
  induction a with
  | stay => simp
  | push _ _ m ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact Pending.full origin ih m.1
    exact ih _ h

theorem get_unique {X : Type} {L : List X} (ok : Distinct L) :
    ∀ i j : Fin L.length, L.get i=L.get j → i=j := by
  induction L with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro e
      rename_i j
      have hit : x=xs.get j := e
      exact False.elim (ok.1 (hit.symm ▸ List.get_mem xs j.val j.isLt))
    · intro e
      rename_i i
      have hit : xs.get i=x := e
      exact False.elim (ok.1 (hit ▸ List.get_mem xs i.val i.isLt))
    intro e
    exact congrArg Fin.succ (ih ok.2 _ _ e)


def limit (n : Nat) := (n*n-1)*(2*n)+1

theorem small (ox : Filled n x) (oy : Filled n y) : displacement n x y < limit n := by
  have bound (i : Number n) (_ : i∈labels n) : weight x y i≤2*n := by
    have a := ox.1.labeled i
    have c := oy.1.labeled i
    simp only [weight,md,InBoard] at a c ⊢
    omega
  have h := total_mono (weight x y) (fun _ => 2*n) (labels n) bound
  rw [sum_flat,labels,Belt.index_size] at h
  exact Nat.lt_succ_of_le h

theorem Run.bound (a : Run s [] D) (origin : Filled n s) : D.length≤mass n (limit n) := by
  have ex (i : Fin D.length) : ∃ t, Index s (D.get i) (limit n) t := by
    have ok := a.full origin _ (List.get_mem D i.val i.isLt)
    obtain ⟨t,g⟩ := Ink.ticket origin ok rfl (Nat.zero_le _)
    exact ⟨_,_,t,small origin ok,g,rfl⟩
  let f := fun i => Classical.choose (ex i)
  have hf (i) : Index s (D.get i) (limit n) (f i) := Classical.choose_spec (ex i)
  apply Ink.distinct_bound f (fun i => (hf i).small)
  intro i j eq
  exact get_unique a.clean.1 i j (Index.inj origin
    (a.full origin _ (List.get_mem D i.val i.isLt))
    (a.full origin _ (List.get_mem D j.val j.isLt)) (hf i) (eq.symm ▸ hf j))

theorem candidate (a : Run s [] D) (sol : Solvable n s) : ∃ y, Pending s D y := by
  have cut {k : Nat} {u : Normal n} (p : Walk (RealEdge n) s k u) (away : u∉D) :
      ∃ y, Pending s D y := by
    induction p with
    | root => exact ⟨s,away,.inl rfl⟩
    | @snoc _ v w _ e ih =>
      by_cases m : v∈D
      · exact ⟨w,away,.inr ⟨v,m,e⟩⟩
      exact ih m
  obtain ⟨k,p⟩ := sol.2
  exact cut p a.clean.2

theorem prefer (a : Pending s D x) : ∃ y, MinKey s D y := by
  generalize e : score n x=k
  induction k using Nat.strongInductionOn generalizing x with
  | ind k ih =>
    by_cases better : ∃ y, Pending s D y ∧ score n y<k
    · obtain ⟨y,p,lt⟩ := better
      exact ih _ lt p rfl
    exact ⟨x,a,fun y p => Nat.le_of_not_lt (fun lt => better ⟨y,p,by omega⟩)⟩

theorem complete (sol : Solvable n s) (a : Run s [] C) : ∃ D, Run s C D ∧ Done s D := by
  generalize d : mass n (limit n)-C.length=k
  induction k using Nat.strongInductionOn generalizing C with
  | ind k ih =>
    by_cases halt : Done s C
    · exact ⟨C,.stay,halt⟩
    obtain ⟨x,hx⟩ := candidate a sol
    obtain ⟨y,m⟩ := prefer hx
    have next := a.push halt m
    have size := next.bound sol.1
    rw [List.length_cons] at size
    have lt : mass n (limit n)-(y::C).length<k := by rw [List.length_cons]; omega
    obtain ⟨D,p,done⟩ := ih _ lt next rfl
    exact ⟨D,(Run.push Run.stay halt m).join p,done⟩

#print axioms complete
end Geo.Basin.Front
