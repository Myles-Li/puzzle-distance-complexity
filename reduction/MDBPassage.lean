-- SPDX-License-Identifier: MIT
import MDBCorner
/-!
只看真实盘上的一条无向边。沿方向串更新空格位置，一次比较即可确定是否穿过。
所用两条边固定在右下角附近，端点仅依赖盘面边长。
-/
namespace MDBudget.Passage
open MDVisit MDJoin MDCalls
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5000

def fromCell (n : Nat) (b : Bool) : Cell :=
  if b then ((n:Int)-9,(n:Int)-409) else ((n:Int)-8,(n:Int)-408)
def toward (n : Nat) : Cell := ((n:Int)-9,(n:Int)-408)

def scan (x y s : Cell) : List Arrow.Dir → Bill Bool
  | [] => .one false
  | d::ds =>
    let t := Arrow.next s d
    let r := scan x y t ds
    ⟨decide ((x=s ∧ y=t) ∨ (y=s ∧ x=t)) || r.val,r.time+3⟩

theorem hit (n : Nat) (x y : Cell) : turn n x=turn n y ↔ x=y :=
  ⟨turn_inj,congrArg _⟩

theorem scan_ok (n : Nat) (x y s : Cell) (ds : List Arrow.Dir) :
    let w := Arrow.ofList n s ds
    ((scan x y s ds).val=true ↔ (turn n x,turn n y)∈w ∨ (turn n y,turn n x)∈w) ∧
    (scan x y s ds).time=3*ds.length+1 := by
  induction ds generalizing s with
  | nil => simp [scan,Arrow.ofList,Bill.one]
  | cons d ds ih =>
    have u := ih (Arrow.next s d)
    simp only [scan,Arrow.ofList,List.mem_cons,Prod.mk.injEq,hit,Bool.or_eq_true,
      decide_eq_true_eq,u.1,u.2,List.length_cons,Nat.mul_succ]
    exact ⟨or_or_or_comm,trivial⟩

def uses (n : Nat) (b : Bool) (ds : List Arrow.Dir) :=
  (scan (fromCell n b) (toward n) (n,n) ds).val=true

variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem position (t : T) (idx : MDGrid.tapIndex N t=2) (b rev : Bool) :
    RouteBook.corner (fixtures N) t b rev=
      if rev then (turn (side N) (toward (side N)),turn (side N) (fromCell (side N) b))
      else (turn (side N) (fromCell (side N) b),turn (side N) (toward (side N))) := by
  cases b <;> cases rev <;>
    simp [RouteBook.corner,fixtures,MDGrid.mount,Mount.pair,Mount.atCell,Edge.turnEdge,
      Edge.source,idx,MDGrid.mid,fromCell,toward,turn] <;> omega

theorem read_mode (t : T) (neq : t≠N.guard) (idx : MDGrid.tapIndex N t=2)
    (b : Bool) (ds : List Arrow.Dir) (ok : strict N ds) :
    uses (side N) b ds ↔ modes N ds t=b := by
  let n := side N
  let w := Arrow.ofList n (n,n) ds
  have sol : Script.ExactWord N w :=
    ⟨Arrow.decode ok.1,(Arrow.of_length _ _ _).trans (ok.2.trans (score N))⟩
  obtain ⟨ys,v,_,rwrd⟩ := Script.send_parse N sol
  have one (rev : Bool) : RouteBook.corner (fixtures N) t b rev∈w ↔
      rev=false ∧ Script.parse N w t=b := by
    have k := RouteBook.raw_corner (units N) (MDGrid.ready N) (installed N) (installed_root N)
        (v.widen (MDGrid.split N)) t neq b rev
    change RouteBook.corner (fixtures N) t b rev ∈ Script.send N (Script.parse N w) ys ↔ _ at k
    rw [rwrd] at k
    exact k
  have a := one false
  have c := one true
  rw [position N t idx] at a c
  have sig : modes N ds t=Script.parse N w t := congrFun
    (Probe.all_exact N ds ok.1 (ok.2.trans (score N))) t
  rw [uses,(scan_ok n _ _ _ _).1,sig]
  exact ⟨fun h => h.elim (fun p => (a.mp p).2)
    (fun p => False.elim (Bool.noConfusion (c.mp p).1)),fun h => .inl (a.mpr ⟨rfl,h⟩)⟩

#print axioms scan_ok
#print axioms position
#print axioms read_mode
end MDBudget.Passage
