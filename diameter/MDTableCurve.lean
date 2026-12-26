-- SPDX-License-Identifier: MIT
-- 按所需方向线性展开一段。升序直接从小到大产生，降序从大到小产生。
import MDTableIndex
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {A T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def forward (f : Nat → A) (l : Nat) : Nat → List A
  | 0 => []
  | n+1 => f l :: forward f (l+1) n

theorem forward_step (f : Nat → A) (l n : Nat) :
    forward f l (n+1)=forward f l n ++ [f (l+n)] := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [forward,ih,show l+1+n=l+n.succ by omega]; rfl

theorem forward_spec (f : Nat → A) (n : Nat) :
    forward f 0 n=series false f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forward_step,ih,Nat.zero_add]; rfl

def serial (b : Bool) (f : Nat → A) (n : Nat) :=
  if b then series true f n else forward f 0 n

theorem serial_eq (b : Bool) (f : Nat → A) (n : Nat) :
    serial b f n=series b f n := by
  cases b
  · exact forward_spec _ _
  rfl

def westbound (x : Arc N) := decide (x.b<x.a)
def short (x : Arc N) := if westbound N x then x.b else x.a
def stretch (x : Arc N) := if westbound N x then x.a-x.b-1 else x.b-x.a-1
def fanout (x : Arc N) :=
  serial false (Rail.v x.pin true) (x.a+1) ++
  (serial (westbound N x) (fun j => Rail.h x.pin (short N x+j+1)) (stretch N x) ++
    serial true (Rail.v x.pin false) (x.a+1))

theorem fan_spec (x : Arc N) : fanout N x=course N x.pin := by
  unfold fanout
  rw [serial_eq,serial_eq,serial_eq]
  rw [Arc.eq N x]
  rfl

def located (x : Arc N) : Rail T C → Block
  | .v _ s j => (legCol N x s,j)
  | .h _ i => (i,x.a)

def shifts (x : Arc N) (a : Rail T C) : MDVisit.Mount :=
  ⟨base (located N x a),westbound N x,match a with
    | .v _ b j => if j=x.a then false else !b
    | .h .. => false⟩

def normal (x : Arc N) : Rail T C → Part
  | .v _ b j => Patch.simple b (decide (j=x.a))
  | .h .. => Patch.horiz

theorem located_eq (x : Arc N) (a : Rail T C) (o : a.owner=x.pin) :
    located N x a=Rail.atBlock N a ∧ shifts N x a=Rail.fixing N a ∧
    normal N x a=Rail.plain N a := by
  rw [Arc.eq N x] at *
  cases a with
  | v e b j =>
    change e=x.pin at o
    subst e
    cases b <;> exact ⟨rfl,rfl,rfl⟩
  | h e i =>
    change e=x.pin at o
    subst e; exact ⟨rfl,rfl,rfl⟩

def stamped (w : Nat) (db : Directory N) (x : Arc N) (a : Rail T C) : Rope (Crossing N) :=
  match readAt N w db (located N x a) with
  | some z => splice z.unit z.port a.vertical
  | none => Rope.done (install (shifts N x a) (normal N x a))

theorem stamped_eq (x : Arc N) (a : Rail T C) (m : a∈course N x.pin) :
    stamped N (width N) (reference N) x a=Rail.lay N a := by
  have q := (in_course N).mp m
  obtain ⟨u,v,t⟩ := located_eq N x a q.1
  rw [stamped,u,v,t,direct N _ (Rail.bound N q.2),Rail.lay]
  cases MDGrid.lookup N (Rail.atBlock N a) <;> rfl

end MDGrid.Tables
