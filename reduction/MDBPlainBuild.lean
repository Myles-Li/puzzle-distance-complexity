-- SPDX-License-Identifier: MIT
import MDBSource
import MDFTripleRows
/-!
直接按三槽公式记录构造原调用网。每个待调度端口都和它的宿主同时产生，
独立扫描每个宿主一次即可。这里还未插入确定优先次序的额外时序门。
-/
namespace MDBudget.Plain
open MDFlow MDScene DirectedTRVB Port
open MDBudget.Input (mapB map_ok doubleB double_ok optionalB optional_ok unionB union_ok
  collect collect_val collect_time linksB links_ok flatten flat_size flat_edge)
open MDBudget.FromTriple (Formula encode catP catP_ok)
open MDFlow.Bip.Source (n m)
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1700000
set_option maxRecDepth 5600
variable {I J : Type}

abbrev T (I J : Type) := Control I J
abbrev C (I J : Type) := MDFlow.Test I J
abbrev Pin (I J : Type) := Port (T I J) (C I J)
abbrev Key (I J : Type) := Option (T I J)
abbrev Lines (I J : Type) := List (Base (T I J) (C I J) × Base (T I J) (C I J))
abbrev Entry (I J : Type) := Key I J × Pin I J

def cap (d r : Nat) := 1000*(d+r+1)+400*(d+r+1)*(6*d+2*r+2)

def signed (a : Formula I J) := doubleB (.one a.atoms)
def pivots (a : Formula I J) := optionalB (signed a)
def tests (a : Formula I J) := unionB (mapB Prod.fst a.clauses) (signed a)
def taps (a : Formula I J) := unionB (pivots a) (doubleB (tests a))

def main (a : Formula I J) : Bill (List (Pin I J)) :=
  let vs := pivots a
  let cs := tests a
  let x := mapB (fun v => tap (.inl v) false) vs.val
  let y := mapB (fun c => clock c (!(Triple.polarity c))) cs.val
  let z := mapB (fun v => tap (.inl v) true) vs.val
  let r := catP (catP x y) z
  ⟨r.val,r.time+vs.time+cs.time+1⟩

def tag (c : C I J) (x y z : Pivot I) : List (Entry I J) :=
  [(some (.inl x),tap (.inr (c,false)) false),
   (some (.inl y),tap (.inr (c,false)) true),
   (some (.inr (c,false)),tap (.inr (c,true)) false),
   (some (.inl z),tap (.inr (c,true)) true),
   (some (.inr (c,true)),clock c (Triple.polarity c))]

def positive (r : FromTriple.Row I J) : Bill (List (Entry I J)) :=
  ⟨tag (.inl r.1) (some r.2.1) (some r.2.2.1) (some r.2.2.2),5⟩

def internal (t : I × Bool) : Bill (List (Entry I J)) :=
  ⟨tag (.inr t) (some (t.1,false)) (some (t.1,true))
    (if t.2 then none else some (t.1,true)),5⟩

def pool (a : Formula I J) : Bill (List (Entry I J)) :=
  catP (collect positive a.clauses) ((signed a).bind (collect internal))

variable [DecidableEq I] [DecidableEq J]

def select (t : T I J) : List (Entry I J) → Bill (List (Pin I J))
  | [] => .one []
  | (s,p)::l =>
    let u := select t l
    ⟨if s=some t then p::u.val else u.val,u.time+2⟩

def code (a : Formula I J) : Key I J → Bill (List (Pin I J))
  | none => main a
  | some t => (pool a).bind (select t)

def table (a : Formula I J) (k : Key I J) : Bill (Lines I J) :=
  let c := code a k
  let r := mapB some c.val
  let w := linksB (marker k) r.val (marker k)
  ⟨w.val,c.time+r.time+w.time+1⟩

def wire (a : Formula I J) : Bill (Lines I J) :=
  (optionalB (taps a)).bind (collect (table a))

def build (a : Formula I J) : Bill (Source.Data (T I J) (C I J)) :=
  let t := taps a
  let c := tests a
  let w := wire a
  ⟨⟨t.val,c.val,.inl none,w.val,[]⟩,t.time+c.time+w.time+1⟩

end MDBudget.Plain
