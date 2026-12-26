-- SPDX-License-Identifier: MIT
import GridWindow

/-!
自适应策略可以依赖整份局部表的每个数字。所有查询前后的内部计算
都不收费。每个节点用一次三重码查询模拟，末叶按查询点所属中心输出。
-/
namespace Grid.Dense.Window
open PuzzleLogic SwitchCost
variable {m k : Nat}

inductive Plan (m : Nat) : Nat → Type where
  | done {k : Nat} (w : Point m) : Plan m k
  | ask {k : Nat} (w : Point m) (next : Profile m → Plan m k) : Plan m (k+1)

abbrev Oracle (m : Nat) := Bits m → Point m → Profile m

namespace Plan

def run (f : Point m → Profile m) : {k : Nat} → Plan m k → Point m
  | _,.done w => w
  | _,.ask w next => run f (next (f w))

def wins (K : Nat) (d : Plan m k) (t : Bits m) : Bool :=
  decide (answer K t (d.run (profile K t)) = K)

def countWins (K : Nat) (ds : List (Plan m k)) (t : Bits m) :=
  Valley.hits (fun d => d.wins K t) ds

theorem solves (pos : 0<m) (K : Nat) (d : Plan m k) (t : Bits m) :
    d.wins K t = true ↔ d.run (profile K t) = code t := by
  rw [wins,decide_eq_true_eq,←global_min pos,answer]
  omega

def shrink (K : Nat) : {k : Nat} → Plan m k → Valley.Strategy m k
  | _,.done w => .done (Valley.copies (decode w))
  | _,.ask w next => .ask (Valley.copies (center w))
      (fun z => shrink K (next (response K w z)))

theorem shrink_eq (pos : 0<m) (K : Nat) (d : Plan m k) (t : Bits m) :
    (d.shrink K).run (Valley.answer 0 t) = Valley.copies (decode (d.run (profile K t))) := by
  induction d with
  | done => rfl
  | ask w next ih =>
    rw [shrink,Valley.Strategy.run,response_eq pos,run]
    exact ih _

theorem transfer (pos : 0<m) (K : Nat) (d : Plan m k) (t : Bits m)
    (yes : d.wins K t = true) : (d.shrink K).wins 0 t = true := by
  rw [Valley.Strategy.solves,shrink_eq pos,(solves pos _ _ _).mp yes,origin _ pos]

def expand : {k : Nat} → Play m k → Plan m k
  | _,.done w => .done w
  | _,.ask w next => .ask w (fun z => expand (next (z w)))

theorem expand_eq (K : Nat) (d : Play m k) (t : Bits m) :
    (expand d).run (profile K t) = d.run (answer K t) := by
  induction d with
  | done => rfl
  | ask w next ih =>
    rw [expand,run,self,Play.run]
    exact ih _

theorem restore (K : Nat) (d : Play m k) (t : Bits m) :
    (expand d).wins K t = d.wins K t := by
  rw [wins,expand_eq]
  rfl

theorem lower (pos : 0<m) (K : Nat) (d : Plan m k)
    (always : ∀ t, d.wins K t = true) : 2^m ≤ k+1 :=
  Valley.Strategy.lower 0 (d.shrink K) (fun t => transfer pos K d t (always t))

theorem sharp (pos : 0<m) (K : Nat) : ∃ d : Plan m (2^m-1), ∀ t, d.wins K t = true := by
  obtain ⟨d,yes⟩ := Play.sharp pos K
  exact ⟨expand d,fun t => (restore _ _ _).trans (yes t)⟩

theorem randomized (pos : 0<m) (K : Nat) (ds : List (Plan m k)) (live : 0 < ds.length)
    (a b : Nat) (ok : ∀ t, a*ds.length ≤ b*countWins K ds t) :
    a*2^m ≤ b*(k+1) := by
  apply Valley.Strategy.randomized 0 (ds.map (shrink K)) (by rwa [List.length_map])
  intro t
  rw [Valley.Strategy.countWins,Valley.hits_map,List.length_map]
  exact Nat.le_trans (ok t) (Nat.mul_le_mul_left _ (Play.hits_mono _ (fun d => transfer pos K d t)))

theorem random_sharp (pos : 0<m) (k K : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Plan m k), ds.length = 2^m ∧ ∀ t, k+1 ≤ countWins K ds t := by
  obtain ⟨ds,len,yes⟩ := Play.random_sharp pos k K room
  refine ⟨ds.map expand,by rw [List.length_map,len],?_⟩
  intro t
  simp only [countWins,Valley.hits_map,restore]
  exact yes t

#print axioms shrink_eq
#print axioms expand_eq
#print axioms lower
#print axioms randomized
#print axioms random_sharp
end Plan
end Grid.Dense.Window
