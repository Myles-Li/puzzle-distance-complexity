-- SPDX-License-Identifier: MIT
import GridDeep

/-!
深盆构造与三重码实例的查询树逐问互译。模拟时只调用一次
对方的数值预言机，然后用公开的量还原本次真实回答。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost
variable {m k : Nat}

inductive Play (m : Nat) : Nat → Type where
  | done {k : Nat} (w : Point m) : Play m k
  | ask {k : Nat} (w : Point m) (next : Nat → Play m k) : Play m (k+1)

namespace Play

def run (f : Point m → Nat) : {k : Nat} → Play m k → Point m
  | _,.done w => w
  | _,.ask w next => run f (next (f w))

def wins (K : Nat) (d : Play m k) (t : Bits m) : Bool :=
  decide (answer K t (d.run (answer K t)) = K)

theorem solves (pos : 0<m) (K : Nat) (d : Play m k) (t : Bits m) :
    d.wins K t = true ↔ d.run (answer K t) = code t := by
  rw [wins,decide_eq_true_eq,←global_min pos,answer]
  omega

def fromLight (K : Nat) (w : Point m) (z : Nat) :=
  K+2*(min (radius m) (distance w (code (decode w)) + z/2))

theorem fromLight_eq (K : Nat) (w : Point m) (t : Bits m) :
    fromLight K w (Valley.answer 0 t (Valley.copies (decode w))) = answer K t w := by
  simp only [fromLight,answer,value,Valley.answer,Valley.value,Valley.noise_copies,
    Valley.decode_copies,Nat.zero_add,Nat.mul_div_cancel_left _ (by decide : 0<2)]

def shrink (K : Nat) : {k : Nat} → Play m k → Valley.Strategy m k
  | _,.done w => .done (Valley.copies (decode w))
  | _,.ask w next => .ask (Valley.copies (decode w))
      (fun z => shrink K (next (fromLight K w z)))

theorem shrink_eq (K : Nat) (d : Play m k) (t : Bits m) :
    (d.shrink K).run (Valley.answer 0 t) = Valley.copies (decode (d.run (answer K t))) := by
  induction d with
  | done => rfl
  | ask w next ih =>
    rw [shrink,Valley.Strategy.run,fromLight_eq,run]
    exact ih _

theorem transfer (pos : 0<m) (K : Nat) (d : Play m k) (t : Bits m)
    (yes : d.wins K t = true) : (d.shrink K).wins 0 t = true := by
  rw [Valley.Strategy.solves,shrink_eq,(solves pos _ _ _).mp yes,origin _ pos]

def fromDeep (K : Nat) (w : Valley.Query m) (z : Nat) :=
  2*Valley.noise w + (z-K)

theorem fromDeep_eq (pos : 0<m) (K : Nat) (w : Valley.Query m) (t : Bits m) :
    fromDeep K w (answer K t (code (Valley.decode w))) = Valley.answer 0 t w := by
  have wide := large pos
  rw [fromDeep,answer,local_value _ (Valley.decode w) _ (by rw [ham_refl];omega),
    ham_refl,Valley.answer,Valley.value]
  omega

def expand (K : Nat) : {k : Nat} → Valley.Strategy m k → Play m k
  | _,.done w => .done (code (Valley.decode w))
  | _,.ask w next => .ask (code (Valley.decode w))
      (fun z => expand K (next (fromDeep K w z)))

theorem expand_eq (pos : 0<m) (K : Nat) (d : Valley.Strategy m k) (t : Bits m) :
    (expand K d).run (answer K t) = code (Valley.decode (d.run (Valley.answer 0 t))) := by
  induction d with
  | done => rfl
  | ask w next ih =>
    rw [expand,run,fromDeep_eq pos,Valley.Strategy.run]
    exact ih _

theorem restore (pos : 0<m) (K : Nat) (d : Valley.Strategy m k) (t : Bits m)
    (yes : d.wins 0 t = true) : (expand K d).wins K t = true := by
  rw [solves pos,expand_eq pos,(Valley.Strategy.solves _ _ _).mp yes,
    Valley.decode_copies]

theorem lower (pos : 0<m) (K : Nat) (d : Play m k)
    (always : ∀ t, d.wins K t = true) : 2^m ≤ k+1 :=
  Valley.Strategy.lower 0 (d.shrink K) (fun t => transfer pos K d t (always t))

theorem sharp (pos : 0<m) (K : Nat) : ∃ d : Play m (2^m-1), ∀ t, d.wins K t = true := by
  obtain ⟨d,yes⟩ := Valley.Strategy.sharp m 0
  exact ⟨expand K d,fun t => restore pos K d t (yes t)⟩

#print axioms shrink_eq
#print axioms expand_eq
#print axioms lower
#print axioms sharp
end Play

namespace Play

theorem hits_mono {V : Type} {f g : V → Bool} (xs : List V)
    (h : ∀ x, f x = true → g x = true) : Valley.hits f xs ≤ Valley.hits g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [Valley.hits,Valley.hits]
    refine Nat.add_le_add ?_ ih
    cases e : f x with
    | false => exact Nat.zero_le _
    | true => rw [h _ e]; exact Nat.le_refl _

def countWins (K : Nat) (ds : List (Play m k)) (t : Bits m) :=
  Valley.hits (fun d => d.wins K t) ds

theorem randomized (pos : 0<m) (K : Nat) (ds : List (Play m k)) (live : 0 < ds.length)
    (a b : Nat) (ok : ∀ t, a*ds.length ≤ b*countWins K ds t) :
    a*2^m ≤ b*(k+1) := by
  apply Valley.Strategy.randomized 0 (ds.map (shrink K)) (by rwa [List.length_map])
  intro t
  rw [Valley.Strategy.countWins,Valley.hits_map,List.length_map]
  exact Nat.le_trans (ok t) (Nat.mul_le_mul_left _ (hits_mono _ (fun d => transfer pos K d t)))

theorem random_sharp (pos : 0<m) (k K : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Play m k), ds.length = 2^m ∧ ∀ t, k+1 ≤ countWins K ds t := by
  obtain ⟨ds,size,yes⟩ := Valley.Strategy.random_sharp m k 0 room
  refine ⟨ds.map (expand K),by rw [List.length_map,size],?_⟩
  intro t
  rw [countWins,Valley.hits_map]
  exact Nat.le_trans (Nat.le_of_eq (yes t).symm)
    (hits_mono _ (fun d => restore pos K d t))

#print axioms randomized
#print axioms random_sharp
end Play

end Grid.Dense
