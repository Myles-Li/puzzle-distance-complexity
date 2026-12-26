-- SPDX-License-Identifier: MIT
-- 可复用的有限覆盖计数。注入与权重都在有界自然数上表示。
import models.Placement
namespace Freight
open SlideCore SharedLine SharedGrid

def Sep {α : Type} (N : Nat) (f : Nat → α) : Prop :=
  ∀ i j, i < N → j < N → f i = f j → i = j

def Covers {α : Type} (N : Nat) (f : Nat → α) (p : α) : Prop :=
  ∃ i, i < N ∧ f i = p

variable {α : Type} [DecidableEq α] {N M n i j : Nat}
  {f g : Nat → α} {p q : Cell}

theorem pick_one (h : Sep N f) (x : α) (w : Nat) :
    total N (fun i => if f i = x then w else 0) ≤ w := by
  by_cases e : Covers N f x
  · obtain ⟨a,ha,rfl⟩ := e
    have eq : total N (fun i => if f i = f a then w else 0) =
        total N (fun i => w * (if i = a then 1 else 0)) := by
      apply total_change
      intro i hi
      by_cases t : i = a
      · subst i; simp
      · simp [t, show f i ≠ f a from fun b => t (h i a hi ha b)]
    rw [eq,total_mul,one_cell,if_pos ha,Nat.mul_one]
    exact Nat.le_refl _
  · have eq : total N (fun i => if f i = x then w else 0) = total N (fun _ => 0) := by
      apply total_change
      intro i hi
      rw [if_neg (show f i ≠ x from fun b => e ⟨i,hi,b⟩)]
    rw [eq,zero_total]
    exact Nat.zero_le _

theorem value_below {F : Nat → Nat} (i : Nat) (hi : i < N) : F i ≤ total N F := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [total]
    by_cases e : i = N
    · subst i; omega
    have := ih (by omega); omega

theorem inc_total (d : Sep N f) (inc : ∀ i, i < N → Covers M g (f i)) (w : α → Nat) :
    total N (fun i => w (f i)) ≤ total M (fun j => w (g j)) := by
  let F := fun i j => if f i = g j then w (g j) else 0
  have step (i) (hi : i < N) : w (f i) ≤ total M (F i) := by
    obtain ⟨j,hj,e⟩ := inc i hi
    have h := value_below (F:=F i) j hj
    simpa [F,e] using h
  have a := total_mono N step
  rw [transpose] at a
  exact Nat.le_trans a (total_mono M (fun j _ => pick_one d (g j) (w (g j))))

theorem inc_card (d : Sep N f) (inc : ∀ i, i < N → Covers M g (f i)) : N ≤ M := by
  have a := inc_total d inc (fun _ => 1)
  simpa only [total_const,Nat.mul_one] using a

theorem tri (p q r : Cell) : dist p r ≤ dist p q + dist q r := by
  unfold dist; omega

theorem dist_cap (hp : inside n p) (hq : inside n q) : dist p q ≤ 2*n := by
  unfold dist; unfold inside at hp hq; omega

def square (n i : Nat) : Cell := (i/n,i%n)

theorem square_inside (hi : i < n*n) : inside n (square n i) := by
  have pos : n > 0 := Nat.pos_of_mul_pos_right (by omega : 0 < n*n)
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr hi, Nat.mod_lt _ pos⟩

theorem square_hit (hp : inside n p) : Covers (n*n) (square n) p := by
  refine ⟨block n p.1 p.2, bgrow hp.1 hp.2,?_⟩
  simp only [square,bdiv hp.2,bmod hp.2]

theorem square_sep (n : Nat) : Sep (n*n) (square n) := by
  intro i j _ _ e
  have r := congrArg Prod.fst e
  have c := congrArg Prod.snd e
  simp only [square] at r c
  have eq := bmake i n
  rw [r,c,bmake] at eq
  exact eq.symm

def Whole (n : Nat) (w : Cell → Nat) := total (n*n) (fun i => w (square n i))

theorem below_whole {F : Nat → Cell} (d : Sep N F) (ok : ∀ i, i < N → inside n (F i))
    (w : Cell → Nat) : total N (fun i => w (F i)) ≤ Whole n w :=
  inc_total d (fun i hi => square_hit (ok i hi)) w

theorem bounded {F : Nat → Cell} (d : Sep N F) (ok : ∀ i, i < N → inside n (F i)) :
    N ≤ n*n := inc_card d (fun i hi => square_hit (ok i hi))

-- 盘在合法步和逆步下保持双射。后续只接受可归位的盘，无需另行假定双射。
structure IsBoard (n : Nat) (A : Board) : Prop where
  valid : ∀ p, inside n p → inside n (A p)
  inj : ∀ p q, inside n p → inside n q → A p = A q → p = q
  onto : ∀ p, inside n p → ∃ q, inside n q ∧ A q = p

theorem exchange_ok {s t : Cell} (hs : inside n s) (ht : inside n t) (hp : inside n p) :
    inside n (exchange s t p) := by
  unfold exchange; split <;> first | assumption | split <;> assumption

theorem IsBoard.sw {s t : Cell} {A : Board} (h : IsBoard n A) (hs : inside n s)
    (ht : inside n t) : IsBoard n (swap s t A) := by
  constructor
  · exact fun _ hp => h.valid _ (exchange_ok hs ht hp)
  · intro p q hp hq e
    have eq := congrArg (exchange s t) (h.inj _ _ (exchange_ok hs ht hp) (exchange_ok hs ht hq) e)
    simpa only [exchange_twice] using eq
  · intro p hp
    obtain ⟨q,hq,e⟩ := h.onto _ hp
    exact ⟨_,exchange_ok hs ht hq,by simp [swap,exchange_twice,e]⟩

theorem IsBoard.moves {s t : Cell} {A B : Board} (h : IsBoard n A) (r : Run n A B s t N) :
    IsBoard n B := by
  induction r with
  | stop _ => exact h
  | step hs ht _ _ ih => exact ih (h.sw hs ht)

theorem of_sol {s t : Cell} {A : Board} (r : Run n A id s t N) : IsBoard n A :=
  IsBoard.moves ⟨fun _ h => h,fun _ _ _ _ h => h,fun p h => ⟨p,h,rfl⟩⟩ r.reverse

end Freight

