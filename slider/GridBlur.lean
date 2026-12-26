-- SPDX-License-Identifier: MIT
import GridLens

/-!
在每份精确费用表上加逐格最坏误差。误差上界为 a/b，读数为分母 b 的非负数。
误差小于一步时，已知费用的奇偶即可恢复表。容许一步时，有一份共同读数
同时适配所有目标。即便交出整个立方体，仍只有均匀猜测的保障。
-/
namespace Grid.Dense.Blur
open Physical PuzzleLogic SwitchCost Window
variable {m k a b : Nat} {p : Panel (width m)}

def Near (a b z d : Nat) := z ≤ b*d+a ∧ b*d ≤ z+a
def Reading (p : Panel (width m)) (a b : Nat) (t : Bits m) (w : Point m) (z : Nat) :=
  ∃ d, Exact p.rule (select p t w) d ∧ Near a b z d

def Table (p : Panel (width m)) (a b : Nat) (t : Bits m) (f : Profile m) :=
  ∀ w, Reading p a b t w (f w)

def common (K b : Nat) (w : Point m) := b*(K+2*baseline w-1)

theorem readings (h : Landscape p) (a b : Nat) (t : Bits m) (w : Point m) (z : Nat) :
    Reading p a b t w z ↔ Near a b z (answer p.base t w) := by
  constructor
  · rintro ⟨d,exactD,near⟩
    rw [←exactD.unique (h.exact _ _)]
    exact near
  exact fun near => ⟨_,h.exact _ _,near⟩

theorem options (K : Nat) (t : Bits m) (w : Point m) :
    K+2*baseline w = answer K t w ∨ K+2*baseline w = answer K t w+2 := by
  have e := exception t w
  unfold answer
  split at e <;> omega

theorem common_ok (h : Landscape p) (wide : b ≤ a) (t : Bits m) :
    Table p a b t (common p.base b) := by
  intro w
  rw [readings h]
  unfold Near common
  have cmp := options p.base t w
  have l : p.base+2*baseline w-1 ≤ answer p.base t w + 1 := by omega
  have r : answer p.base t w ≤ p.base+2*baseline w-1+1 := by omega
  have one := Nat.mul_le_mul_left b l
  have two := Nat.mul_le_mul_left b r
  rw [Nat.mul_succ] at one two
  omega

def restore (K b z : Nat) (w : Point m) :=
  if z < common K b w then K+2*baseline w-2 else K+2*baseline w

theorem recover (h : Landscape p) (clear : a < b) {t : Bits m} {w : Point m} {z : Nat}
    (ok : Reading p a b t w z) : restore p.base b z w = answer p.base t w := by
  rw [readings h] at ok
  unfold Near at ok
  unfold restore common
  rcases options p.base t w with eq|eq
  · rw [eq]
    by_cases no : answer p.base t w = 0
    · simp [no]
    have lb := congrArg (fun x : Nat => b*x)
      (show answer p.base t w = answer p.base t w - 1 + 1 by omega)
    simp only [Nat.mul_succ] at lb
    rw [if_neg (by omega)]
  rw [eq,show answer p.base t w+2-1 = answer p.base t w+1 by omega,Nat.mul_succ,
    if_pos (by omega)]
  omega

#print axioms common_ok
#print axioms recover

abbrev Guess (m : Nat) := Profile m → Point m

def win (K : Nat) (t : Bits m) (f : Profile m) (g : Guess m) :=
  decide (answer K t (g f) = K)

def wins (K : Nat) (gs : List (Guess m)) (t : Bits m) (f : Profile m) :=
  Valley.hits (win K t f) gs

theorem true_cost (h : Landscape p) (t : Bits m) (f : Profile m) (g : Guess m) :
    win p.base t f g = true ↔ Within p.rule (select p t (g f)) p.base := by
  rw [win,decide_eq_true_eq,(h.exact _ _).threshold,answer]
  omega

def fixed (f : Profile m) (g : Guess m) : Valley.Strategy m 0 :=
  .done (Valley.copies (decode (g f)))

theorem carry (pos : 0<m) (K : Nat) (t : Bits m) (f : Profile m) (g : Guess m)
    (yes : win K t f g = true) : (fixed f g).wins 0 t = true := by
  rw [win,decide_eq_true_eq,answer] at yes
  have eq := (global_min pos t (g f)).mp (by omega)
  rw [Valley.Strategy.solves,fixed,Valley.Strategy.run,eq,origin _ pos]

theorem blind (pos : 0<m) (h : Landscape p) (wide : b ≤ a)
    (gs : List (Guess m)) (live : 0<gs.length) (r s : Nat)
    (guarantee : ∀ t f, Table p a b t f → r*gs.length ≤ s*wins p.base gs t f) :
    r*2^m ≤ s := by
  let f := @common m p.base b
  have judge (t : Bits m) :
      r*(gs.map (fixed f)).length ≤ s*Valley.Strategy.countWins 0 (gs.map (fixed f)) t := by
    rw [Valley.Strategy.countWins,Valley.hits_map,List.length_map]
    exact Nat.le_trans (guarantee t f (common_ok h wide t))
      (Nat.mul_le_mul_left _ (Play.hits_mono _ (carry pos p.base t f)))
  simpa using Valley.Strategy.randomized 0 _ (by rwa [List.length_map]) r s judge

theorem sharp (m K : Nat) : ∃ gs : List (Guess m), gs.length = 2^m ∧
    ∀ t f, 1 ≤ wins K gs t f := by
  refine ⟨(words m).map (fun x _ => code x),by rw [List.length_map,words_size],?_⟩
  intro t f
  rw [wins,Valley.hits_map]
  have ok (xs : List (Bits m)) (mem : t ∈ xs) :
      1 ≤ Valley.hits (fun x => win K t f (fun _ => code x)) xs := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rw [Valley.hits]
      rcases List.mem_cons.mp mem with rfl|rest
      · have yes : win K t f (fun _ => code t) = true := by
          rw [win,decide_eq_true_eq,answer]
          cases m with
          | zero => simp [value,radius]
          | succ => rw [(global_min (Nat.succ_pos _) _ _).mpr rfl]; omega
        rw [yes]
        exact Nat.le_add_right _ _
      exact Nat.le_trans (ih rest) (Nat.le_add_left _ _)
  exact ok _ (((words_list m).2 _).mpr trivial)

#print axioms true_cost
#print axioms blind
#print axioms sharp

end Grid.Dense.Blur
