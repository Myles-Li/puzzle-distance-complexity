-- SPDX-License-Identifier: MIT
-- 按下一张牌分类。两类经一次换位后具有相同的已揭示部分，后续总和完全一致。
import AvgUniform
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n i j r k z : Nat} {A C : Board} {w : Board → Nat}

def near (A C : Board) := ∃ p q, ∀ x, x≠p → x≠q → A x=C x

def slow (n z : Nat) (w : Board → Nat) := ∀ A C, Regular n A → Regular n C → near A C →
    z*w A≤(z+1)*w C

theorem near.symm (e : near A C) : near C A := by
  obtain ⟨p,q,h⟩ := e
  exact ⟨p,q,fun x xp xq => (h x xp xq).symm⟩

theorem near.take (e : near A C) (n i j : Nat) :
    near (BoardSpread.take n i j A) (BoardSpread.take n i j C) := by
  obtain ⟨p,q,h⟩ := e
  let τ := exchange (Freight.square n i) (Freight.square n j)
  have test {x y : Cell} (no : x≠τ y) : τ x ≠ y := by
    intro yes;apply no
    rw [←yes];exact (exchange_twice _ _ _).symm
  exact ⟨τ p,τ q,fun _ a b => h _ (test a) (test b)⟩

theorem near_step (A : Board) (n r i : Nat) : near A (take n r i A) := by
  refine ⟨Freight.square n r,Freight.square n i,?_⟩
  intro x p q
  simp [take,swap,exchange,p,q]

theorem slow_mix (s : slow n z w) (h : r≤n*n) : slow n z (mix n w r) := by
  induction r with
  | zero => exact s
  | succ r ih =>
    intro A C a b e
    rw [mix,mix,←total_mul,←total_mul]
    apply total_mono
    intro i hi
    exact ih (by omega) _ _ (take_ok a h hi) (take_ok b h hi) (e.take _ _ _)

theorem couple (a : Regular n A) (h : r<n*n) (hi : i<r+1) (hj : j<r+1) :
    ∃ C, Regular n C ∧ near (take n r i A) C ∧ agree n r C (take n r j A) := by
  let k := if j=r then i else if i=j then r else j
  have hk : k<r+1 := by dsimp only [k];repeat' first | omega | split
  have eq : take n r i A (Freight.square n k)=A (Freight.square n j) := by
    by_cases top : j=r
    · subst j
      by_cases same : i=r
      · subst i;simp [k,take,swap,exchange]
      have ne : Freight.square n i≠Freight.square n r :=
        fun d => same (square_sep n _ _ (by omega) h d)
      simp [k,take,swap,exchange,ne]
    have ne : Freight.square n j≠Freight.square n r :=
      fun d => top (square_sep n _ _ (by omega) h d)
    by_cases same : i=j
    · subst i
      simp [k,take,swap,exchange,top,ne]
    have ni : Freight.square n j≠Freight.square n i :=
      fun d => same (square_sep n _ _ (by omega) (by omega) d.symm)
    simp [k,take,swap,exchange,top,ne,ni,same]
  refine ⟨_,take_ok (take_ok a h hi) h hk,near_step _ _ _ _,take_agree ?_ h hk hj eq⟩
  intro t low high
  have p : Freight.square n t ≠ Freight.square n r := by
    intro d;have := square_sep n _ _ high h d;omega
  have q : Freight.square n t ≠ Freight.square n i := by
    intro d;have := square_sep n _ _ high (by omega : i<n*n) d;omega
  simp [take,swap,exchange,p,q]

theorem slow_row (s : slow n z w) (a : Regular n A) (h : r<n*n)
    (hi : i<r+1) (hj : j<r+1) :
    z*mix n w r (take n r i A)≤(z+1)*mix n w r (take n r j A) := by
  obtain ⟨C,b,e,ag⟩ := couple a h hi hj
  rw [←shuffle_equal b (take_ok a h hj) ag (by omega)]
  exact slow_mix s (by omega) _ _ (take_ok a h hi) b e

end BoardSpread
#print axioms BoardSpread.slow_row
