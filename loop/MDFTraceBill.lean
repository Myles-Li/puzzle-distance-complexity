-- SPDX-License-Identifier: MIT
-- 按保底模式从根逐线追踪。每次查表从第一项开始，故不依赖随机访问。
import MDFWireBill
import MDFBridge
namespace MDBudget.Input
open MDFlow MDScene MDFlow.Input
set_option synthInstance.maxSize 2000

abbrev Address (cs : Raw) := Base (T cs) (C cs)

def walk (cs : Raw) (edges : Edges cs) (p : Address cs) : Nat → Bill (List (Pin cs))
  | 0 => .one []
  | k+1 =>
    let l := find p edges
    match l.val with
    | none => ⟨[],l.time+1⟩
    | some i =>
      let w := walk cs edges (some (out (modes cs) i)) k
      ⟨i::w.val,l.time+w.time+1⟩

theorem walk_time (cs : Raw) (edges : Edges cs) (p : Address cs) (k : Nat) :
    (walk cs edges p k).time≤(edges.length+2)*k+1 := by
  induction k generalizing p with
  | zero => simp [walk,Bill.one]
  | succ k ih =>
    have b := (find_ok p edges).2
    rw [walk,Nat.mul_succ]
    dsimp only
    split
    · have a := Nat.zero_le ((edges.length+2)*k)
      dsimp only
      omega
    · rename_i i _
      have a := ih (some (out (modes cs) i))
      dsimp only
      omega

theorem wire_find (cs : Raw) (p : Address cs) :
    (find p (wires cs)).val=(net cs).wire p :=
  (find_ok p _).1.trans (flat_lookup (S cs).partition (S cs).taps p)

theorem walk_val {cs : Raw} {p q : Address cs} {xs : List (Pin cs)}
    (f : Follows (net cs).wire (modes cs) p xs q) :
    (walk cs (wires cs) p xs.length).val=xs := by
  induction f with
  | done => rfl
  | step e _ ih =>
    rw [List.length_cons,walk]
    dsimp only
    rw [wire_find,e]
    exact congrArg (List.cons _) ih

def traceB (cs : Raw) (edges : Edges cs) : Bill (List (Pin cs)) :=
  let k := size edges
  let w := walk cs edges none (k.val-1)
  ⟨w.val,k.time+w.time+1⟩

def traceCost (m : Nat) := 74*m+37+(74*m+36)*(74*m+34)

theorem trace_ok {cs : Raw} (h : Three cs) :
    (traceB cs (wires cs)).val=trace cs ∧
    (traceB cs (wires cs)).time≤traceCost cs.length := by
  obtain ⟨q,f,_⟩ := (backup cs).1.route
  have a := trace_size cs
  have u := (linear h).2.2
  have b : width cs-1=(trace cs).length := by omega
  have t := walk_time cs (wires cs) none (trace cs).length
  rw [wiresLen] at t
  have y : (width cs+2)*(trace cs).length≤(74*cs.length+36)*(74*cs.length+34) :=
    Nat.mul_le_mul (by omega) (by omega)
  dsimp only [traceB,traceCost]
  rw [(size_ok _).1,(size_ok _).2,wiresLen,b]
  exact ⟨walk_val f,by omega⟩

#print axioms walk_val
#print axioms trace_ok
end MDBudget.Input
