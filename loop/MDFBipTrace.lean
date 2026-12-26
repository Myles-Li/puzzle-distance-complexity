-- SPDX-License-Identifier: MIT
-- 空独立集的模式是简单的标签检查。每次从线表头开始顺序查找。
import MDFBipWires
namespace MDBudget.Bipartite
open MDFlow MDScene MDFlow.Bip DirectedTRVB
open MDBudget.Input (find find_ok size_ok flat_lookup)
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]

abbrev Address (L R E : Type) := Base (Tap L R) E

def walk (edges : Edges L R E) (p : Address L R E) : Nat → Bill (List (Event L R E))
  | 0 => .one []
  | k+1 =>
    let l := find p edges
    match l.val with
    | none => ⟨[],l.time+1⟩
    | some i =>
      let w := walk edges (some (out (modes empty) i)) k
      ⟨i::w.val,l.time+w.time+1⟩

theorem walk_time (edges : Edges L R E) (p : Address L R E) (k : Nat) :
    (walk edges p k).time≤(edges.length+2)*k+1 := by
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
      have a := ih (some (out (modes empty) i))
      dsimp only
      omega

theorem wire_find (G : Graph L R E) (p : Address L R E) :
    (find p (wires G)).val=(net G).wire p :=
  (find_ok p _).1.trans (flat_lookup (partition G) (taps G) p)

theorem walk_val (G : Graph L R E) {p q : Address L R E} {xs : List (Event L R E)}
    (f : Follows (net G).wire (modes empty) p xs q) :
    (walk (wires G) p xs.length).val=xs := by
  induction f with
  | done => rfl
  | step z _ ih =>
    rw [List.length_cons,walk]
    dsimp only
    rw [wire_find,z]
    exact congrArg (List.cons _) ih

def traceB (edges : Edges L R E) : Bill (List (Event L R E)) :=
  let k := Input.size edges
  let w := walk edges none (k.val-1)
  ⟨w.val,k.time+w.time+1⟩

def traceCost (u m : Nat) := 3*u+2*m+4+(3*u+2*m+3)*(3*u+2*m)

theorem trace_ok (G : Graph L R E) :
    (traceB (wires G)).val=word G (modes empty) ∧
    (traceB (wires G)).time≤traceCost (v G) (e G) := by
  obtain ⟨q,f,_⟩ := (known G).1.route
  have a := valid_length (known G).1
  change (word G (modes empty)).length=3*(taps G).seq.length+2*e G at a
  rw [tap_len] at a
  have y := walk_val G f
  rw [a] at y
  dsimp only [traceB,traceCost]
  rw [(size_ok _).1,(size_ok _).2,wiresLen,width,Nat.add_sub_cancel]
  have t := walk_time (wires G) none (3*v G+2*e G)
  rw [wiresLen,width,Nat.add_assoc _ 1 2,show (1:Nat)+2=3 from rfl] at t
  exact ⟨y,by omega⟩

#print axioms trace_ok
end MDBudget.Bipartite
