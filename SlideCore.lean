-- 标准方盘的滑步语义与局部动作接口。坐标从零计，空格另作标记。
import Init
namespace SlideCore

abbrev Cell := Nat × Nat
abbrev Board := Cell → Cell

def inside (n : Nat) (p : Cell) : Prop := p.1 < n ∧ p.2 < n

def dist (p q : Cell) : Nat :=
  (p.1-q.1) + (q.1-p.1) + (p.2-q.2) + (q.2-p.2)

def exchange (a b p : Cell) : Cell :=
  if p = a then b else if p = b then a else p

def swap (a b : Cell) (B : Board) : Board := fun p => B (exchange a b p)

def sameColor (a b : Cell) : Prop := dist a b % 2 = 0
instance (a b : Cell) : Decidable (sameColor a b) := by unfold sameColor; infer_instance

def jump (s t u v : Cell) (B : Board) : Board :=
  if sameColor s t then swap u v (swap s t B) else swap s t B

inductive Run (n : Nat) : Board → Board → Cell → Cell → Nat → Prop where
  | stop {B : Board} {s : Cell} {k : Nat} (hs : inside n s) : Run n B B s s k
  | step {B C : Board} {s u t : Cell} {k : Nat}
      (hs : inside n s) (hu : inside n u) (adj : dist s u = 1)
      (tail : Run n (swap s u B) C u t k) : Run n B C s t (k+1)

-- 某个左上角为 o、高 h、宽 w 的矩形，深度估计只用 h+w。
def fits (n : Nat) (o : Cell) (h w : Nat) : Prop :=
  5 ≤ h ∧ 5 ≤ w ∧ o.1 + h ≤ n ∧ o.2 + w ≤ n

def within (o : Cell) (h w : Nat) (p : Cell) : Prop :=
  o.1 ≤ p.1 ∧ p.1 < o.1+h ∧ o.2 ≤ p.2 ∧ p.2 < o.2+w

def BlankJump (K : Nat) : Prop :=
  ∀ {n : Nat} {o : Cell} {h w : Nat} {s t u v : Cell} (B : Board),
    fits n o h w → within o h w s → within o h w t → within o h w u → within o h w v →
    s ≠ t → s ≠ u → s ≠ v → t ≠ u → t ≠ v → u ≠ v →
    Run n B (jump s t u v B) s t (K * (h+w))

def DoubleSwap (K : Nat) : Prop :=
  ∀ {n : Nat} {o : Cell} {h w : Nat} {s a b c d : Cell} (B : Board),
    fits n o h w → within o h w s → within o h w a → within o h w b →
    within o h w c → within o h w d →
    s ≠ a → s ≠ b → s ≠ c → s ≠ d → a ≠ b → c ≠ d →
    Run n B (swap c d (swap a b B)) s s (K * (h+w))

end SlideCore

namespace SlideCore
variable {n k l : Nat} {A B C : Board} {s t u : Cell}

theorem dist_symm (p q : Cell) : dist p q = dist q p := by
  unfold dist
  omega

theorem exchange_symm (a b p : Cell) : exchange a b p = exchange b a p := by
  unfold exchange
  split <;> split <;> simp_all

theorem exchange_twice (a b p : Cell) : exchange a b (exchange a b p) = p := by
  by_cases ha : p = a
  · subst p; by_cases e : b = a <;> simp [exchange, e]
  by_cases hb : p = b
  · subst p; simp [exchange, ha]
  simp [exchange, ha, hb]

theorem swap_comm (a b : Cell) (B : Board) : swap a b B = swap b a B := by
  funext p
  unfold swap
  rw [exchange_symm]

@[simp] theorem swap_twice (a b : Cell) (B : Board) : swap a b (swap a b B) = B := by
  funext p
  simp only [swap, exchange_twice]

theorem Run.single (A : Board) (hs : inside n s) (ht : inside n t)
    (adj : dist s t = 1) : Run n A (swap s t A) s t 1 :=
  .step hs ht adj (.stop ht)

theorem Run.src (r : Run n A B s t k) : inside n s := by
  cases r with
  | stop h => exact h
  | step h _ _ _ => exact h

theorem Run.dst (r : Run n A B s t k) : inside n t := by
  induction r with
  | stop h => exact h
  | step _ _ _ _ ih => exact ih

theorem Run.weaken (r : Run n A B s t k) (bound : k ≤ l) :
    Run n A B s t l := by
  induction r generalizing l with
  | stop h => exact .stop h
  | step hs ht adj _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .step hs ht adj (ih (by omega))

theorem Run.trans (r : Run n A B s t k) (q : Run n B C t u l) :
    Run n A C s u (k+l) := by
  induction r with
  | stop _ => exact q.weaken (by omega)
  | step hs ht adj _ ih =>
    rw [Nat.succ_add]
    exact .step hs ht adj (ih q)

theorem Run.reverse (r : Run n A B s t k) : Run n B A t s k := by
  induction r with
  | stop h => exact .stop h
  | @step A C s u t k hs hu adj _ ih =>
    have q := Run.single (swap s u A) hu hs ((dist_symm u s).trans adj)
    rw [swap_comm u s, swap_twice] at q
    exact ih.trans q

end SlideCore
