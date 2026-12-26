/-
SPDX-License-Identifier: MIT
由严格前缀的编码族，导出两个真实搜索执行记录中的不同状态数界。
-/
import AStar
import IDAStar
import Budget
set_option maxHeartbeats 600000
namespace OptimalSearch

variable {X I : Type}

theorem distinct_image {f : I → X} (injective : ∀ i j, f i=f j → i=j)
    {codes : List I} (distinct : Distinct codes) : Distinct (codes.map f) := by
  induction codes with
  | nil => trivial
  | cons a codes ih =>
    obtain ⟨absent,tail⟩ := distinct
    refine ⟨?_,ih tail⟩
    intro m
    obtain ⟨j,hj,e⟩ := List.mem_map.mp m
    exact absent ((injective j a e) ▸ hj)

variable [DecidableEq X]

def dedup : List X → List X
  | [] => []
  | a::l => if a∈l then dedup l else a::dedup l
def cardinal (l : List X) := (dedup l).length

theorem mem_dedup (x : X) (l : List X) : x∈dedup l ↔ x∈l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    by_cases h : a∈l
    · rw [dedup,if_pos h,ih]
      constructor
      · intro e; exact List.mem_cons.mpr (Or.inr e)
      · intro e; rcases List.mem_cons.mp e with e|e
        · subst x; exact h
        · exact e
    · simp [dedup,h,ih]

theorem dedup_distinct (l : List X) : Distinct (dedup l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [dedup]
    split
    · exact ih
    · next h => exact ⟨mt (mem_dedup _ _).mp h,ih⟩

def remove (x : X) (l : List X) := l.filter (fun y => decide (y≠x))

theorem remove_bound (x : X) (l : List X) :
    (remove x l).length ≤ l.length ∧ (x∈l → (remove x l).length < l.length) := by
  induction l with
  | nil => simp [remove]
  | cons a l ih =>
    by_cases e : a=x
    · subst a
      simp [remove] at ih
      simp [remove,List.filter]
      omega
    · have w : x≠a := Ne.symm e
      simp [remove] at ih
      simp [remove,List.filter,e,w]
      exact ⟨ih.1,fun hx => Nat.succ_lt_succ (ih.2 hx)⟩

theorem length_le {l r : List X} (d : Distinct l) (inc : ∀ x, x∈l → x∈r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := d
    have s := (remove_bound a r).2 (inc a (by simp))
    have k : l.length ≤ (remove a r).length := by
      apply ih tail
      intro x hx
      apply List.mem_filter.mpr
      refine ⟨inc _ (by simp [hx]),decide_eq_true ?_⟩
      intro eq
      subst x
      exact fresh hx
    simp only [List.length_cons]
    omega

theorem count_codes {f : I → X} (injective : ∀ i j, f i=f j → i=j)
    {codes : List I} (distinct : Distinct codes) (seen : List X)
    (all : ∀ i, f i ∈ seen) : codes.length ≤ cardinal seen := by
  have d := distinct_image injective distinct
  rw [← List.length_map (f:=f)]
  apply length_le d
  intro x hx
  obtain ⟨i,_,e⟩ := List.mem_map.mp hx
  rw [← e]
  exact (mem_dedup _ _).mpr (all i)

variable {E : X → X → Prop} {s t : X} {next : X → List X}
variable {h : X → Nat} {scale C D : Nat}

-- 对任意编码类型，每个有限无重复子表中所有编号都被不同盘面实现。
theorem both (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (solution : Walk E s D t)
    (lower : ∀ k, Walk E s k t → C≤k) (first : h s < scale*C)
    (prune : Bool) (out : I → X)
    (injective : ∀ i j, out i=out j → i=j)
    (small : ∀ i, ∃ k, Strict E h scale C s k (out i)) :
    ∃ st u r a,
      AStar.run next h scale t (AStar.remaining next s D (AStar.init s)+1)
        (AStar.init s) = some (st,u) ∧
      IDAStar.run next h scale s t prune (scale*D+1) = some r ∧
      r.last=some a ∧
      IDAStar.trial next h scale s t prune a.threshold = .failed (some r.threshold) a.log ∧
      a.threshold<r.threshold ∧ r.threshold=scale*r.goal.g ∧
      Exact E s t u.g ∧ Exact E s t r.goal.g ∧
      (∀ i, out i ∈ st.history.map AStar.Node.x ∧ out i ∈ a.log.map IDAStar.Frame.x) ∧
      ∀ codes : List I, Distinct codes →
        codes.length ≤ cardinal (st.history.map AStar.Node.x) ∧
        codes.length ≤ cardinal (a.log.map IDAStar.Frame.x) := by
  obtain ⟨st,u,runA,exactA,covA⟩ := AStar.solve enum adm positive solution lower
  obtain ⟨r,a,runI,last,_,atOpt,exactI,bad,up,covI⟩ :=
    IDAStar.last_failed enum adm positive solution lower first prune
  have all : ∀ i, out i ∈ st.history.map AStar.Node.x ∧ out i ∈ a.log.map IDAStar.Frame.x := by
    intro i
    obtain ⟨k,p⟩ := small i
    obtain ⟨z,hz,ez,_⟩ := covA k _ p
    obtain ⟨v,hv,ev,_⟩ := covI k _ p
    exact ⟨List.mem_map.mpr ⟨z,hz,ez⟩,List.mem_map.mpr ⟨v,hv,ev⟩⟩
  refine ⟨st,u,r,a,runA,runI,last,bad,up,atOpt,exactA,exactI,all,?_⟩
  intro codes d
  exact ⟨count_codes injective d _ (fun i => (all i).1),
         count_codes injective d _ (fun i => (all i).2)⟩

#print axioms both
end OptimalSearch
