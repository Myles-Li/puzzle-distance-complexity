-- SPDX-License-Identifier: MIT
-- 合并单矩形表和不可解计数，证明逐项计数给出原始定义中的精确分数。
import SteerTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r : Nat} {A : Board}

def failures (n r : Nat) (A : Board) : List Ticket.Watch → Nat
  | [] => 0
  | w::L => consult n w r A+failures n r A L

theorem failures_eq (h : r≤n*n) (a : Regular n A) (L : List Ticket.Watch) :
    failures n r A L=mix n (Ticket.loss n L) r A := by
  induction L with
  | nil =>
    rw [failures,mix_fixed h a _ 0 (fun X _ => by rw [Ticket.loss]),Nat.mul_zero]
  | cons w L ih =>
    rw [failures,consult_eq w h A,ih,←add_mix]
    rfl

def fast (n : Nat) (L : List Ticket.Watch) (r : Nat) (A : Board) :=
  mass r-(badCount n r A+failures n r A L)

theorem score_fast (hn : 5≤n) (h : r≤n*n) (a : Regular n A) (L : List Ticket.Watch) :
    fast n L r A=score n (fault n L) r A := by
  rw [fast,badCount_eq hn h a,failures_eq h a L,←add_mix]
  rfl

#print axioms failures_eq
#print axioms score_fast
end BoardSpread.Steer

