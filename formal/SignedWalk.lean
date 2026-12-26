-- SPDX-License-Identifier: MIT
-- 每列只在 -1、0、1 之间移动。正负切换用两次真实单位步。
import SignedTrace
namespace LoopLock.Ternary
open Step

def ternary (a : Int → Int) : Prop := ∀ c, a c= -1 ∨ a c=0 ∨ a c=1

theorem ternary_zero : ternary zeroVec := fun _ => Or.inr (Or.inl rfl)

def shift (j a b : Int) : Word :=
  if a=b then [] else if norm (a-b)=2 then
    [V j (decide (a < b)),V j (decide (a < b))]
  else [V j (decide (a < b))]

def walk (a b : Int → Int) : Nat → Word
  | 0 => []
  | k+1 => shift (k : Int) (a k) (b k) ++ walk a b k

theorem shift_cost {j a b : Int} (ha : a= -1 ∨ a=0 ∨ a=1) (hb : b= -1 ∨ b=0 ∨ b=1) :
    ((shift j a b).length : Int) = norm (a-b) := by
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    subst a <;> subst b <;> simp [shift,norm]

theorem shift_effect {j a b : Int} (ha : a= -1 ∨ a=0 ∨ a=1) (hb : b= -1 ∨ b=0 ∨ b=1)
    (n c : Int) :
    vy n c (shift j a b) = if c%n=j%n then b-a else 0 := by
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
    subst a <;> subst b <;> simp [shift,vy,dy,unit,norm] <;> split <;> omega

theorem walk_cost {a b : Int → Int} (ha : ternary a) (hb : ternary b) (k : Nat) :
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
    · unfold shift at sh; split at sh <;> try split at sh
      all_goals simp at sh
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
      · split at sh <;> simp at sh <;> omega
    · exact ih (by omega) _ _ w

theorem walk_partial {n : Int} {a b : Int → Int} (hn : 0 < n)
    (ha : ternary a) (hb : ternary b) {k : Nat} (hk : (k : Int) ≤ n) (c : Int) :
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
    (ha : ternary a) (hb : ternary b) (pa : periodic n a) (pb : periodic n b) (c : Int) :
    a c + vy n c (walk a b n.toNat) = b c := by
  have eq := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  rw [walk_partial hn ha hb (by omega),eq,if_pos (Int.emod_lt_of_pos _ hn),pa c,pb c]
  omega

theorem prefixSigned {n : Int} {x : Int → Int → Int} {a b : Int → Int}
    {w : Word} {rows : List Int} (h : Plan n x b rows w)
    (hn : 0 < n) (ha : ternary a) (hb : ternary b) (pa : periodic n a) (pb : periodic n b) :
    Plan n x a rows (walk a b n.toNat++w) :=
  h.prefixV (walk_vertical a b _) (walk_effect hn ha hb pa pb)

def route (n : Int) (rows : List Int) (own : Int → Int) (y : Int → Int → Int)
    (a : Int → Int) : List Int → Word
  | [] => walk a zeroVec n.toNat
  | v::vs => walk a (y v) n.toNat ++
             (pushRows (block rows own v) ++ route n rows own y (y v) vs)

theorem route_cost {n : Int} {rows : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int} (byy : ∀ i, ternary (y i))
    (ba : ternary a) (pi : List Int) :
    ((route n rows own y a pi).length : Int) =
       ((unroll rows own pi).length : Int)+travel n y a pi := by
  induction pi generalizing a with
  | nil =>
    rw [route,walk_cost ba ternary_zero,travel_nil]
    simp [weight,unroll,zeroVec]
  | cons v vs ih =>
    rw [route,unroll,List.length_append,List.length_append,List.length_append,
      pushRows,List.length_map,Int.ofNat_add,Int.ofNat_add,Int.ofNat_add,
      travel_cons,walk_cost ba (byy _),ih (byy _)]
    unfold delta
    omega

theorem route_legal {n : Int} {rows : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int}
    (hn : 0 < n) (valid : ∀ r, r ∈ rows → 0 ≤ r ∧ r<n) (pi : List Int) :
    Legal n (route n rows own y a pi) := by
  have tn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  induction pi generalizing a with
  | nil => exact walk_legal (by omega) _ _
  | cons v vs ih =>
    exact (walk_legal (by omega) _ _).append
      ((push_legal (fun r h => valid _ (mem_block.mp h).1)).append ih)

theorem route_plan {n : Int} {rows pi : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int}
    (hn : 0 < n) (byy : ∀ i, ternary (y i)) (py : ∀ i, periodic n (y i))
    (ba : ternary a) (pa : periodic n a) (du : distinct (unroll rows own pi)) :
    Plan n (fun r => y (own r)) a (unroll rows own pi) (route n rows own y a pi) := by
  induction pi generalizing a with
  | nil =>
    have p : Plan n (fun r => y (own r)) zeroVec [] [] := .stop (fun _ => rfl)
    have e := prefixSigned p hn ba ternary_zero pa (period_zero n)
    rw [List.append_nil] at e
    exact e
  | cons v vs ih =>
    rw [unroll] at du
    have tail := ih (byy v) (py v) (distinct_cat.mp du).2.1
    have h := tail.prefixH du (fun r m i => by rw [(mem_block.mp m).2])
    exact prefixSigned h hn ba (byy v) pa (py v)

theorem reorder_signed {n t : Int} {rows xs cols : List Int} {x : Int → Int → Int}
    (h : Signed n t rows cols x) (ord : Order rows xs) : Signed n t xs cols x := by
  exact ⟨h.positive,fun r hr => h.canonical _ ((ord.members _).mp hr),
    fun r hr => h.bits _ ((ord.members _).mp hr),
    fun r hr => h.support _ ((ord.members _).mp hr),
    fun r s hr hs => h.sep _ _ ((ord.members _).mp hr) ((ord.members _).mp hs)⟩

#print axioms route_cost
#print axioms route_plan
end LoopLock.Ternary

