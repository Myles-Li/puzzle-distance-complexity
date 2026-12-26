-- SPDX-License-Identifier: MIT
-- 逐格暴露的有限置换。交换最后一个未定位置后，剩余位置可继续统一求和。
import sparse.BoardRoster
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M r i j : Nat} {B : Nat → Board} {A C : Board}

def take (n r i : Nat) := swap (Freight.square n r) (Freight.square n i)

def mix (n : Nat) (w : Board → Nat) : Nat → Board → Nat
  | 0, A => w A
  | r+1,A => total (r+1) (fun i => mix n w r (take n r i A))

def mass : Nat → Nat
  | 0 => 1
  | r+1 => (r+1)*mass r

theorem mass_pos (r : Nat) : 0<mass r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

theorem take_ok (a : Regular n A) (h : r<n*n) (hi : i<r+1) :
    Regular n (take n r i A) :=
  a.sw (square_inside h) (square_inside (by omega : i<n*n))

def agree (n r : Nat) (A C : Board) : Prop :=
  ∀ j, r≤j → j<n*n → A (Freight.square n j)=C (Freight.square n j)

theorem take_agree (e : agree n (r+1) A C) (h : r<n*n) (hi : i<r+1) (hj : j<r+1)
    (eq : A (Freight.square n i)=C (Freight.square n j)) :
    agree n r (take n r i A) (take n r j C) := by
  intro k lo hk
  by_cases er : k=r
  · subst k;simpa [take,swap,exchange] using eq
  have a : Freight.square n k≠Freight.square n r := fun t => er (square_sep n k r hk h t)
  have b : Freight.square n k≠Freight.square n i := by
    intro t;have := square_sep n k i hk (by omega) t;omega
  have c : Freight.square n k≠Freight.square n j := by
    intro t;have := square_sep n k j hk (by omega) t;omega
  simpa [take,swap,exchange,a,b,c] using e k (by omega) hk

theorem agree_zero (a : Regular n A) (b : Regular n C) (e : agree n 0 A C) : A=C := by
  funext p
  by_cases h : inside n p
  · obtain ⟨j,hj,rfl⟩ := square_hit h
    exact e j (Nat.zero_le _) hj
  have a0 : A p=p := Classical.byContradiction (fun t => h (a.ok p t))
  have b0 : C p=p := Classical.byContradiction (fun t => h (b.ok p t))
  exact a0.trans b0.symm

theorem prefix_target (a : Regular n A) (b : Regular n C) (e : agree n r A C)
    (h : r≤n*n) (hi : i<r) :
    ∃ j, j<r ∧ A (Freight.square n i)=C (Freight.square n j) := by
  let f := fun j => C (Freight.square n j)
  have sep : Freight.Sep (n*n) f :=
    fun i j hi hj eq => square_sep _ _ _ hi hj (b.inj eq)
  have ok (j) (hj : j<n*n) : inside n (f j) := b.board.valid _ (square_inside hj)
  have ii := Nat.lt_of_lt_of_le hi h
  obtain ⟨j,hj,eq⟩ := full sep ok (Nat.le_refl _) (a.board.valid _ (square_inside ii))
  refine ⟨j,?_,eq.symm⟩
  by_cases last : r≤j
  · have t := square_sep n j i hj ii (a.inj ((e j last hj).trans eq))
    omega
  omega

theorem shuffle_equal (a : Regular n A) (b : Regular n C) (e : agree n r A C)
    (h : r≤n*n) (w : Board → Nat) : mix n w r A=mix n w r C := by
  induction r generalizing A C with
  | zero => rw [agree_zero a b e]
  | succ r ih =>
    have bd : r<n*n := h
    have step : ∀ A C, Regular n A → Regular n C → agree n (r+1) A C →
        mix n w (r+1) A ≤ mix n w (r+1) C := by
      intro X Y rx ry ex
      let F := fun i => take n r i Y
      have links : ∀ i, i<r+1 → ∃ j, j<r+1 ∧ X (Freight.square n i)=Y (Freight.square n j) :=
        fun _ hi => prefix_target rx ry ex h hi
      let idx := fun i => if t : i<r+1 then (links i t).choose else 0
      have hit (i) (hi : i<r+1) :
          idx i<r+1 ∧ X (Freight.square n i)=Y (Freight.square n (idx i)) := by
        simp only [idx,dif_pos hi];exact (links i hi).choose_spec
      have sep : Freight.Sep (r+1) idx := by
        intro i j hi hj eq
        have s := (hit i hi).2
        rw [eq,←(hit j hj).2] at s
        exact square_sep _ _ _ (by omega : i<n*n) (by omega : j<n*n) (rx.inj s)
      rw [mix,mix]
      refine Nat.le_trans (Nat.le_of_eq (total_change _ (g:=fun i => mix n w r (F (idx i))) ?_)) ?_
      · intro i hi
        obtain ⟨lim,same⟩ := hit _ hi
        exact ih (take_ok rx bd hi) (take_ok ry bd lim) (take_agree ex bd hi lim same) (by omega)
      exact inc_total sep (g:=id) (fun _ hi => ⟨_,(hit _ hi).1,rfl⟩) (fun i => mix n w r (F i))
    exact Nat.le_antisymm (step _ _ a b e) (step _ _ b a (fun k h hk => (e k h hk).symm))
end BoardSpread
#print axioms BoardSpread.shuffle_equal
