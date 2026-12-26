-- SPDX-License-Identifier: MIT
-- 按层填表，每层保存二维整数数组，转移只看上一层。核对每个可查询的表项。
import SteerRect
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r i b c m : Nat}

def build {α : Type} : Nat → (Nat → α) → List α
  | 0,_ => []
  | m+1,f => f 0::build m (fun j => f (j+1))

theorem fetch {α : Type} (f : Nat → α) (z : α) (h : i<m) :
    (build m f).getD i z=f i := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [build,List.getD_cons_succ]
      exact ih _ (by omega)

abbrev Layer := List (List Nat)

def fill (N : Nat) (f : Nat → Nat → Nat) : Layer :=
  build (N+1) (fun j => build (2*N+1) (f j))

def read (D : Layer) (b c : Nat) := (D.getD b []).getD c 0

theorem read_fill (f : Nat → Nat → Nat) (hb : b≤m) (hc : c≤2*m) :
    read (fill m f) b c=f b c := by
  rw [read,fill,fetch _ _ (show b<m+1 by omega),fetch _ _ (show c<2*m+1 by omega)]

def table (n : Nat) (w : Ticket.Watch) : Nat → Layer
  | 0 => fill (n*n) (fun _ c => reject w c)
  | r+1 =>
    let D := table n w r
    fill (n*n) (fun b c =>
      b*read D (b-1) (c+source n w.region r)+(r+1-b)*read D b c)

theorem source_le (s : Cut) (j : Nat) : source n s j≤1 := by
  unfold source bit
  split <;> omega

theorem table_eq (w : Ticket.Watch) (hb : b≤n*n) (hc : c+r≤2*(n*n)) :
    read (table n w r) b c=countDP n w r b c := by
  induction r generalizing b c with
  | zero => rw [table,read_fill _ hb (by omega),countDP]
  | succ r ih =>
    have x := source_le (n:=n) w.region r
    rw [table]
    dsimp only
    rw [read_fill _ hb (by omega),countDP,ih (by omega) (by omega),ih hb (by omega)]

theorem mark_le (s : Cut) (A : Board) (j : Nat) : mark n s A j≤1 := by
  unfold mark bit
  split <;> omega

theorem small_sum (f : Nat → Nat) (m : Nat) (bd : ∀ i, f i≤1) :
    total m f≤m := by
  refine Nat.le_trans (total_mono m (g:=fun _ => 1) (fun i _ => bd i)) ?_
  rw [total_const,Nat.mul_one];exact Nat.le_refl _

def consult (n : Nat) (w : Ticket.Watch) (r : Nat) (A : Board) :=
  read (table n w r) (left n w.region A r) (fixed n w.region A r)

theorem consult_eq (w : Ticket.Watch) (h : r≤n*n) (A : Board) :
    consult n w r A=mix n (fun X => Ticket.indicator (¬w.pass n X)) r A := by
  have lo : left n w.region A r≤n*n :=
    Nat.le_trans (small_sum _ _ (mark_le w.region A)) h
  have hi : fixed n w.region A r≤n*n := by
    apply small_sum
    intro j
    split
    · exact Nat.mul_le_mul (source_le _ _) (mark_le _ _ _)
    exact Nat.zero_le _
  exact (table_eq w lo (by omega : fixed n w.region A r+r≤2*(n*n))).trans (watch_eq w h A)

#print axioms fetch
#print axioms table_eq
#print axioms consult_eq
end BoardSpread.Steer

