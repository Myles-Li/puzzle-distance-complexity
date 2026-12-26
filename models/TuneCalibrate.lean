-- SPDX-License-Identifier: MIT
-- 只投入两个逻辑盘及一块已知严格解的矩形盘。用矩形宽度控制总和的一半的余数。
import TuneModes
namespace MDFlow.Input.Tune
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair Pair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

variable {f g : Raw} (hf : Three f) (hg : Three g)
def panels (u : Nat) (i : Fin 3) : Item :=
  if i.val=0 then .raw f hf else if i.val=1 then .raw (both f g) (both_three hf hg)
  else .strip u

def pitch (f g : Raw) (q : Nat) := 3672*(f.length+g.length)+1755+q+22

def trio (q u : Nat) (bound : u≤q) : Line 3 where
  atI := panels hf hg u
  D := pitch f g q
  pos := by decide
  far i := by
    unfold panels pitch
    split
    · have h := (Sharp.reduction f hf).2.1
      change Sharp.side f+4*3+8≤_
      omega
    split
    · have h := (Sharp.reduction (both f g) (both_three hf hg)).2.1
      rw [both_len] at h
      change Sharp.side (both f g)+4*3+8≤_
      omega
    change u+2+4*3+8≤_
    omega

theorem trio_extra (q u : Nat) (bound : u≤q) :
    (trio hf hg q u bound).extra=2 := by rfl

def anchor (f g : Raw) (q : Nat) :=
  6*pitch f g q+Sharp.budget f/2+Sharp.budget (both f g)/2+2

theorem trio_total (q u : Nat) (bound : u≤q) :
    (trio hf hg q u bound).M=2*(anchor f g q+u) := by
  rw [(trio hf hg q u bound).facts.2.2.2]
  change 4*(3*pitch f g q)+(Sharp.budget f+(Sharp.budget (both f g)+
    (Geo.score (u+2) (Strip.board u)+0)))=_
  rw [Strip.score]
  have a := even f
  have b := even (both f g)
  unfold anchor
  omega

def shift (f g : Raw) (q r : Nat) := q-(anchor f g q-r)%q
def blocks (f g : Raw) (q r : Nat) := (anchor f g q-r)/q+1

theorem aligned (f g : Raw) (q r : Nat) (p : 0<q) (small : r≤2) :
    anchor f g q+shift f g q r=q*blocks f g q r+r := by
  have a := Nat.mod_add_div (anchor f g q-r) q
  have m := Nat.mod_lt (anchor f g q-r) p
  have n : 2≤anchor f g q := by unfold anchor; omega
  unfold shift blocks
  rw [Nat.mul_add,Nat.mul_one]
  omega

def line (q r : Nat) := trio hf hg q (shift f g q r) (Nat.sub_le _ _)
theorem amount (q r : Nat) (p : 0<q) (small : r≤2) :
    (line hf hg q r).M=2*(q*blocks f g q r+r) := by
  rw [line,trio_total,aligned _ _ q r p small]

-- 三个可能的距离落在阈值之前两步、恰在阈值、阈值之后两步。
def test (f g : Raw) (A : Printed) (a b : Nat) : Prop :=
  let v := A.M+a*A.M/b
  Filled A.n A.board ∧ A.board.2=corner A.n ∧
  (∀ j, Geo.weight (rowGoal A.n) A.board j≤2) ∧
  Track A.board A.word (rowGoal A.n) ∧ A.word.length=v+2 ∧
  (A.optimal v ↔ Sat f ∧ ¬Sat g) ∧
  (A.optimal (v+2) ↔ ¬ Sat f) ∧ (A.optimal (v-2) ↔ Sat f ∧ Sat g)

theorem coded {q r a b t : Nat} {A : Printed}
    (ok : A.Priced (t+(line hf hg q r).extra) (t+(line hf hg q r).errors))
    (eq : a*A.M/b=2*(t+1)) : test f g A a b := by
  let L := line hf hg q r
  have w := ok.size
  have h : L.extra=2 := trio_extra hf hg _ _ _
  change A.word.length=A.M+2*(t+L.extra) at w
  have value (z : Nat) : A.optimal z ↔ z=A.M+2*(t+L.errors) := by
    constructor
    · intro j
      exact Nat.le_antisymm (j.2 _ ok.exact.1) (ok.exact.2 _ j.1)
    intro e
    rw [e]
    exact ok.exact
  have bad : L.errors=(if lost f then 1 else 0)+((if lost (both f g) then 1 else 0)+0) := rfl
  refine ⟨ok.full,ok.blank,ok.short,ok.supplied,by omega,?_⟩
  rw [value,value,value,bad]
  by_cases p : Sat f
  · by_cases u : Sat g
    · simp [p,u,lost_false.mpr p,lost_false.mpr (both_sat.mpr ⟨p,u⟩)]
      omega
    have z := lost_true.mpr (show ¬Sat (both f g) from fun v => u (both_sat.mp v).2)
    simp [p,u,lost_false.mpr p,z]
    omega
  have z := lost_true.mpr (show ¬Sat (both f g) from fun v => p (both_sat.mp v).1)
  simp [p,lost_true.mpr p,z]
  omega

#print axioms amount
#print axioms coded
end MDFlow.Input.Tune
