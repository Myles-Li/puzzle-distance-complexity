-- SPDX-License-Identifier: MIT
-- 以实用计数替换全排列求和。返回相同的改选次数和最后盘面。
import SteerCount
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r : Nat} {A B : Board}

-- 最大值下标每轮只计算一次。遇到相同分数保留原下标。
def argmax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let j := argmax f t
    if f j<f (t+1) then t+1 else j

theorem argmax_eq (f g : Nat → Nat) (t : Nat) (eq : ∀ i, i<t+1 → f i=g i) :
    argmax f t=best g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have lim := best_lt g t
    simp only [best,argmax,ih (fun i hi => eq i (by omega)),eq _ (by omega : best g t<t+1+1),
      eq _ (Nat.lt_succ_self (t+1))]

def applyRow (n z : Nat) (L : List Ticket.Watch) : Nat → Board → Board → Board → Nat × Board
  | 0,_,B,_ => (0,B)
  | r+1,A,B,X =>
    let i := argmax (fun i => if A (Freight.square n i)=X (Freight.square n r) then 1 else 0) r
    let a := fun j => fast n L r (take n r j B)
    let j := argmax a r
    let changed := alter z (a j) (a i)
    let t := applyRow n z L r (take n r i A) (take n r (if changed then j else i) B) X
    ((if changed then 1 else 0)+t.1,t.2)

theorem apply_eq (hn : 5≤n) (h : r≤n*n) (b : Regular n B)
    (L : List Ticket.Watch) (z : Nat) (A X : Board) :
    applyRow n z L r A B X=plan n z (fault n L) r A B X := by
  induction r generalizing A B with
  | zero => rfl
  | succ r ih =>
    let get := fun i => if A (Freight.square n i)=X (Freight.square n r) then 1 else 0
    let a := fun j => fast n L r (take n r j B)
    let v := row n (fault n L) r B
    have ok : ∀ i, i<r+1 → a i=v i :=
      fun _ hi => score_fast hn (by omega) (take_ok b h hi) L
    have ii := best_lt get r
    have jj := best_lt v r
    have next_ok := next_lt v z ii
    have recurs := ih (by omega) (take_ok b h next_ok) (take n r (best get r) A)
    rw [applyRow,plan]
    dsimp only
    rw [argmax_eq get get r (fun _ _ => rfl),argmax_eq a v r ok]
    dsimp only [a] at ok
    rw [ok _ jj,ok _ ii]
    exact congrArg (fun t : Nat × Board => (fee v z r (best get r)+t.1,t.2)) recurs

def execute (n z : Nat) (L : List Ticket.Watch) (X : Board) :=
  applyRow n z L (n*n) id id X

theorem execute_eq (hn : 5≤n) (z : Nat) (L : List Ticket.Watch) (X : Board) :
    execute n z L X=output n z (fault n L) X :=
  apply_eq hn (Nat.le_refl _) (regular_id n) L z id X

#print axioms argmax_eq
#print axioms apply_eq
#print axioms execute_eq
end BoardSpread.Steer

