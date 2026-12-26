-- SPDX-License-Identifier: MIT
-- 读取真实数字华容道局面。两种顺序都用该顺序下的目标格编号。
import SlideCore
import models.PatternSearch

namespace SizeFloor
open SlideCore

-- false 按行，true 按列。下标从零计。
def code (n : Nat) (col : Bool) (p : Cell) : Nat :=
  if col then p.2 * n + p.1 else p.1 * n + p.2

def cellAt (n : Nat) (col : Bool) (i : Nat) : Cell :=
  if col then (i % n, i / n) else (i / n, i % n)

def labels (n : Nat) (col : Bool) (A : Board) (i : Nat) : Nat :=
  code n col (A (cellAt n col i))

def seqFrom (f : Nat → Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => f start :: seqFrom f (start+1) m

-- 读出空格之前和之后的两段，跳过空格本身。
def dropBlank (N b : Nat) (f : Nat → Nat) : List Nat :=
  seqFrom f 0 b ++ seqFrom f (b+1) (N-1-b)

def reading (n : Nat) (col : Bool) (A : Board) (b : Cell) : List Nat :=
  dropBlank (n*n) (code n col b) (labels n col A)

def readings (n : Nat) (A : Board) (b : Cell) : PatternSearch.PairRead :=
  (reading n false A b, reading n true A b)

end SizeFloor
