-- SPDX-License-Identifier: MIT
-- 在同一棵 Fisher-Yates 决策树上计算指数矩。分数随修改后的盘变化，输入仍用原来的均匀计数。
import SteerBoard
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r i j z : Nat} {A B X : Board} {f : Board → Nat}

theorem prior (h : r<n*n) (hi : i<r+1)
    (e : agree n r (take n r i A) X) : agree n (r+1) A X := by
  intro j j0 j1
  have b : Freight.square n j ≠ Freight.square n r := fun t => by
    have := square_sep _ _ _ j1 h t;omega
  have c : Freight.square n j ≠ Freight.square n i := fun t => by
    have := square_sep _ _ _ j1 (by omega : i<n*n) t;omega
  simpa [take,swap,exchange,b,c] using e j (by omega) j1

theorem mul_mix {w v : Board → Nat} (h : r≤n*n) (a : Regular n A) (k : Nat)
    (eq : ∀ X, Regular n X → agree n r A X → w X=k*v X) :
    mix n w r A=k*mix n v r A := by
  induction r generalizing A with
  | zero => exact eq _ a (fun _ _ _ => rfl)
  | succ r ih =>
    rw [mix,mix,←total_mul]
    exact total_change _ (fun i hi => ih (by omega) (take_ok a h hi)
      (fun X x e => eq X x (prior h hi e)))

def cost (z r k : Nat) := (z+1)^k*z^(r-k)

theorem cost_step (a : Nat → Nat) (z r i : Nat) {k : Nat} (lim : k≤r) :
    cost z (r+1) (fee a z r i+k)=pay z (peak a r) (a i)*cost z r k := by
  rw [fee,pay,cost,cost];split
  · rw [show 1+k=k+1 by omega,show r+1-(k+1)=r-k by omega,Nat.pow_succ]
    ac_rfl
  · rw [Nat.zero_add,show r+1-k=(r-k)+1 by omega,Nat.pow_succ]
    ac_rfl

def bill (n z : Nat) (f : Board → Nat) (r : Nat) (A B X : Board) :=
  cost z r (plan n z f r A B X).1

def expense (n z : Nat) (f : Board → Nat) (r : Nat) (A B : Board) :=
  mix n (bill n z f r A B) r A

theorem expand (a : Regular n A) (h : r<n*n) (B : Board) (z : Nat) (f : Board → Nat) :
    let v := row n f r B
    expense n z f (r+1) A B=total (r+1) (fun i =>
      pay z (peak v r) (v i) * expense n z f r (take n r i A) (take n r (next v z r i) B)) := by
  dsimp only [expense]
  rw [mix]
  apply total_change
  intro i hi
  apply mul_mix (by omega) (take_ok a h hi)
  intro X x e
  rw [bill,bill,plan_step a x h hi e]
  exact cost_step _ _ _ _ (cap _ _ _ _ _ _ _)

def money (z r : Nat) := (z^2+1)^r*(mass r*mass r)

theorem moment (a : Regular n A) (h : r≤n*n) (hz : 0<z) (p : 0<score n f r B) :
    score n f r B * (z^r*expense n z f r A B) ≤ money z r := by
  induction r generalizing A B with
  | zero =>
    simp [expense,bill,mix,cost,plan,money,mass,score];omega
  | succ r ih =>
    let v := row n f r B
    let g := fun i => expense n z f r (take n r i A) (take n r (next v z r i) B)
    have u : ∀ i, i<r+1 → keep z (peak v r) (v i)*(z^r*g i)≤money z r := by
      intro i hi
      rw [←next_val v]
      exact ih (take_ok a h hi) (by omega) (step_pos p hz i)
    have main := average v (fun i => z^r*g i) (fun i hi => best_ge v hi) (flow _ _ _ _) p u
    have e : total (r+1) (fun i => pay z (peak v r) (v i)*(z^r*g i)) =
        z^r*expense n z f (r+1) A B := by
      rw [expand a h,←total_mul]
      exact total_change _ (fun i _ => Nat.mul_left_comm _ _ _)
    unfold peak at e
    dsimp only at main
    rw [e] at main
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans main (Nat.le_of_eq ?_))
    · rw [Nat.pow_succ]; ac_rfl
    · rw [money,money,Nat.pow_succ (z^2+1) r,mass];ac_rfl

#print axioms expand
#print axioms moment
end BoardSpread.Steer

