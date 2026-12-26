-- SPDX-License-Identifier: MIT
-- 门头在 y<32 的区域。根有两列，每门占据互不相交的八列区间。
import MDFNet
import MDScene
namespace MDGrid
open MDFlow DirectedTRVB

abbrev Pin (T C : Type) := Option (Port T C)
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def tapIndex (t : T) : Nat := pos t N.taps.seq
def clockIndex (c : C) : Nat := N.taps.seq.length + pos c N.clocks.seq
def gates := N.taps.seq.length + N.clocks.seq.length
def width := 8*gates N + 4
def side := 17*width N + 55
def mid (j : Nat) : Int := 17*(8+8*(j:Int))

def owner : Pin T C → Option (Sum T C)
  | none => none
  | some (.tap t _) | some (.back t) => some (.inl t)
  | some (.clock c _) => some (.inr c)

def head : Option (Sum T C) → Nat
  | none => 0
  | some (.inl t) => 5 + 8*tapIndex N t
  | some (.inr c) => 5 + 8*clockIndex N c

-- 各门沿下边界左至右。true 对应出端，false 对应入端。
def slot : Pin T C → Bool → Nat
  | none, b => if b then 1 else 0
  | some (.tap _ false), b => if b then 1 else 0
  | some (.tap _ true), b => if b then 5 else 4
  | some (.back _), b => if b then 2 else 6
  | some (.clock _ false), b => if b then 4 else 2
  | some (.clock _ true), b => if b then 3 else 1

def column (i : Pin T C) (outgoing : Bool) : Nat := head N (owner i) + slot i outgoing
def xpos (i : Pin T C) (outgoing : Bool) : Int := 17*(column N i outgoing:Int)

theorem index_lt {A : Type} [DecidableEq A] (e : Enum A) (x : A) :
    pos x e.seq < e.seq.length := by
  have a (l : List A) (h : x ∈ l) : pos x l < l.length := by
    induction l with
    | nil => contradiction
    | cons y l ih =>
      rw [pos,List.length_cons]
      split
      · omega
      · rename_i ne
        exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left ne))
  exact a e.seq (e.every x)

theorem tap_lt (t : T) : tapIndex N t < N.taps.seq.length := index_lt _ _
theorem clock_lo (c : C) : N.taps.seq.length ≤ clockIndex N c := Nat.le_add_right _ _
theorem clock_lt (c : C) : clockIndex N c < gates N := by
  unfold clockIndex gates
  exact Nat.add_lt_add_left (index_lt _ _) _

theorem tap_inj {v w : T} (eq : tapIndex N v = tapIndex N w) : v=w :=
  pos_inj (N.taps.every _) (N.taps.every _) eq

theorem clock_inj {v w : C} (eq : clockIndex N v = clockIndex N w) : v=w :=
  pos_inj (N.clocks.every _) (N.clocks.every _) (Nat.add_left_cancel eq)

theorem root_x (a : Bool) : xpos N none a = if a then 17 else 0 := by cases a <;> rfl

theorem tap_x (t : T) (j a : Bool) :
    xpos N (some (.tap t j)) a = mid (tapIndex N t) +
      (if j then (if a then 34 else 17) else (if a then -34 else -51)) := by
  cases j <;> cases a <;> simp [xpos,column,owner,head,slot,mid] <;> omega

theorem back_x (t : T) (a : Bool) :
    xpos N (some (.back t)) a = mid (tapIndex N t) + (if a then -17 else 51) := by
  cases a <;> simp [xpos,column,owner,head,slot,mid] <;> omega

theorem clock_x (c : C) (j a : Bool) :
    xpos N (some (.clock c j)) a = mid (clockIndex N c) +
      (if j then (if a then 0 else -34) else (if a then 17 else -17)) := by
  cases j <;> cases a <;> simp [xpos,column,owner,head,slot,mid] <;> omega

end MDGrid

