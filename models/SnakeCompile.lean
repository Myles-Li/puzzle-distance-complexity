-- SPDX-License-Identifier: MIT
-- 给定公式，任取四倍边长以上的目标尺寸和容许超额，在环上装入 t 个必要绕行块。
import SnakeArea
import SnakeMake
namespace MDFlow.Input.Area
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1800000
set_option maxRecDepth 3400
variable {cs : Raw} {N c : Nat}

def platform (cs : Raw) (N c : Nat) (s : newSide cs≤N) (f : fits N c) :=
  Snake.make (Sharp.side cs) N (c/2) (Sharp.real cs).pos
    (Nat.le_trans (large cs) s) s f

def board (cs : Raw) (N c : Nat) (s : newSide cs≤N) (f : fits N c) :=
  Snake.output (platform cs N c s f) (Sharp.start cs)

def supplied (cs : Raw) (N c : Nat) (s : newSide cs≤N) (f : fits N c) :=
  Snake.emit (platform cs N c s f) (backup cs)

theorem compile (h : Three cs) (s : newSide cs≤N) (f : fits N c) :
    Answer cs N c (board cs N c s f) (supplied cs N c s f) :=
  by_ring h c (platform cs N c s f)

theorem arbitrary (h : Three cs) (f : fits (newSide cs) c) :
    let N := newSide cs
    Answer cs N c (board cs N c (Nat.le_refl _) f) (supplied cs N c (Nat.le_refl _) f) :=
  @compile cs (newSide cs) c h (Nat.le_refl _) f

def quota (a b N : Nat) := a*(N*N)/b

theorem slope (h : Three cs) (a b : Nat) (p : 0<b) (u : 128*a≤b) :
    let N := newSide cs
    let c := quota a b N
    let f := fraction p u N
    Answer cs N c (board cs N c (Nat.le_refl _) f) (supplied cs N c (Nat.le_refl _) f) :=
  @arbitrary cs (quota a b (newSide cs)) h (fraction p u (newSide cs))

#print axioms compile
#print axioms arbitrary
#print axioms slope
end MDFlow.Input.Area
