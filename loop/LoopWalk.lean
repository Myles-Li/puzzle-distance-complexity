-- 单位步的显式编码。列偏移改变一位就恰好出手一次。
import LoopRows
namespace LoopLock
open Step

structure Legal (n : Int) (w : Word) : Prop where
  row : validRows n w
  col : ∀ j b, V j b ∈ w → 0 ≤ j ∧ j < n

theorem Legal.append {n : Int} {u v : Word} (a : Legal n u) (b : Legal n v) :
    Legal n (u++v) := by
  constructor
  · exact fun i d h => (mem_cat.mp h).elim (a.row i d) (b.row i d)
  · exact fun i d h => (mem_cat.mp h).elim (a.col i d) (b.col i d)

def shift (j a b : Int) : Word :=
  if a=b then [] else [V j (decide (a < b))]

def walk (a b : Int → Int) : Nat → Word
  | 0 => []
  | k+1 => shift (k : Int) (a k) (b k) ++ walk a b k

theorem shift_cost {j a b : Int} (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    ((shift j a b).length : Int) = norm (a-b) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    subst a <;> subst b <;> simp [shift,norm]

theorem shift_effect {j a b : Int} (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (n c : Int) :
    vy n c (shift j a b) = if c%n=j%n then b-a else 0 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    subst a <;> subst b <;> simp [shift,vy,dy,unit]

theorem walk_cost {a b : Int → Int} (ha : binary a) (hb : binary b) (k : Nat) :
    ((walk a b k).length : Int) = total k (fun c => norm (a c-b c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk,total,List.length_append,Int.ofNat_add,ih,shift_cost (ha _) (hb _)]

theorem walk_vertical (a b : Int → Int) (k : Nat) :
    ∀ r d, H r d ∉ walk a b k := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    intro r d m
    rcases mem_cat.mp m with sh|w
    · unfold shift at sh; split at sh <;> simp at sh
    · exact ih r d w

theorem walk_legal {n : Int} {k : Nat} (hk : (k : Int) ≤ n) (a b : Int → Int) :
    Legal n (walk a b k) := by
  refine ⟨fun r d h => False.elim (walk_vertical a b k r d h),?_⟩
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    intro j d m
    rcases mem_cat.mp m with sh|w
    · unfold shift at sh
      split at sh
      · simp at sh
      · simp at sh; omega
    · exact ih (by omega) _ _ w

theorem walk_partial {n : Int} {a b : Int → Int} (hn : 0 < n)
    (ha : binary a) (hb : binary b) {k : Nat} (hk : (k : Int) ≤ n) (c : Int) :
    vy n c (walk a b k) =
      if c%n < (k : Int) then b (c%n)-a (c%n) else 0 := by
  induction k with
  | zero =>
    have h := Int.emod_nonneg c (show n ≠ 0 by omega)
    rw [walk,vy,if_neg (by omega)]
  | succ k ih =>
    rw [walk,vy_append,ih (by omega),shift_effect (ha _) (hb _),
        Int.emod_eq_of_lt (show 0 ≤ (k : Int) by omega) (by omega)]
    by_cases h : c%n=(k : Int)
    · rw [h,if_pos rfl,if_neg (by omega),if_pos (by omega),Int.add_zero]
    · rw [if_neg h,Int.zero_add]
      split <;> split <;> omega

theorem walk_effect {n : Int} {a b : Int → Int} (hn : 0 < n)
    (ha : binary a) (hb : binary b) (pa : periodic n a) (pb : periodic n b) (c : Int) :
    a c + vy n c (walk a b n.toNat) = b c := by
  have eq := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  rw [walk_partial hn ha hb (by omega),eq,if_pos (Int.emod_lt_of_pos _ hn),pa c,pb c]
  omega

theorem Plan.prefixV {n : Int} {x : Int → Int → Int} {a b : Int → Int}
    {u v : Word} {rows : List Int} (h : Plan n x b rows v)
    (vertical : ∀ r d, H r d ∉ u) (effect : ∀ c, a c + vy n c u = b c) :
    Plan n x a rows (u++v) := by
  induction u generalizing a with
  | nil =>
    have eq : a=b := by funext i; simpa [vy] using effect i
    rw [eq,List.nil_append]; exact h
  | cons s u ih =>
    cases s with
    | H r d => exact False.elim (vertical r d (List.mem_cons_self _ _))
    | V j d =>
      apply Plan.vertical
      apply ih (fun r b m => vertical r b (List.mem_cons.mpr (Or.inr m)))
      intro c
      rw [Int.add_assoc]
      exact effect c

theorem Plan.prefixWalk {n : Int} {x : Int → Int → Int} {a b : Int → Int}
    {w : Word} {rows : List Int} (h : Plan n x b rows w)
    (hn : 0 < n) (ha : binary a) (hb : binary b) (pa : periodic n a) (pb : periodic n b) :
    Plan n x a rows (walk a b n.toNat++w) :=
  h.prefixV (walk_vertical a b _) (walk_effect hn ha hb pa pb)

#print axioms Plan.prefixWalk
#print axioms walk_legal
#print axioms walk_cost
end LoopLock
