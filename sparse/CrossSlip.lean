-- 实槽顺序的读数。未使用的余类是重数，不影响角色或小段。
import sparse.CrossGuide
namespace Ticket.Fold
open SlideCore
structure Slip where
  cell : Cell
  mark : Cell
  index : Nat
  role : Nat
end Ticket.Fold

namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Slip}

open Rated (macroId minorId seats)
open Rated (Mesh cornerAt)

def read (k R i : Nat) : Slip :=
  let w := i/(k*k)/(R*R)/R
  ⟨square k (macroId k i),square R (minorId k R i),w/2,w%2⟩

def Slip.ok (p : Slip) (k R Q : Nat) :=
  inside k p.cell ∧ inside R p.mark ∧ p.index<Q ∧ p.role<2

theorem Setup.read_ok (z : Setup k R J Q) (hi : i<quota k R Q) : (read k R i).ok k R Q := by
  have kp := Nat.mul_pos z.rows z.rows
  have rp := Nat.mul_pos z.width z.width
  have big : i/(k*k)/(R*R)<quantity R Q :=
    (Nat.div_lt_iff_lt_mul rp).mpr ((Nat.div_lt_iff_lt_mul kp).mpr hi)
  exact ⟨square_inside (Nat.mod_lt _ kp),square_inside (Nat.mod_lt _ rp),
    (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr ((Nat.div_lt_iff_lt_mul z.width).mpr big),
    Nat.mod_lt _ (by decide)⟩

def fixed (w : Cell) (r : Nat) := if r=0 then w.1 else w.2
def joint (u v : Cell) (r : Nat) := if r=0 then (u.1,v.2) else (v.1,u.2)

theorem fixed_ok {w : Cell} (h : inside R w) (r : Nat) : fixed w r<R := by
  unfold fixed;split
  · exact h.1
  exact h.2
theorem spare_ok {w : Cell} (h : inside R w) (r : Nat) : spare w r<R := by
  unfold spare;split
  · exact h.2
  exact h.1
theorem joined {u v : Cell} (hu : inside R u) (hv : inside R v) (r : Nat) :
    inside R (joint u v r) := by
  unfold joint;split
  · exact ⟨hu.1,hv.2⟩
  exact ⟨hv.1,hu.2⟩

theorem joint_pair (u v : Cell) (r2 : r<2) :
    residue (joint u v r) r (spare u r)=u ∧
    residue (joint u v r) (1-r) (spare v (1-r))=v := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>exact ⟨rfl,rfl⟩

theorem joint_iff (u v a : Cell) (r2 : r<2) :
    joint u v r=a ↔ fixed u r=fixed a r ∧ fixed v (1-r)=fixed a (1-r) := by
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · cases a;simp [joint,fixed]
  cases a;simp [joint,fixed,and_comm]

def instant (R Q : Nat) (p q : Slip) :=
  block Q (coord R (joint p.mark q.mark p.role)) p.index
noncomputable def ask (z : Setup k R J Q) (p q : Slip) :=
  block 2 ((partition R Q z.stages).part (instant R Q p q)) p.role
def per (D : Nat) (p : Slip) (r : Nat) := cube D p.cell (spare p.mark r)

theorem per_ok (sq : D*D=R) (a : p.ok k R Q) (r : Nat) : inside (k*D) (per D p r) :=
  cube_ok sq a.1 (spare_ok a.2.1 r)

theorem ready (a : p.ok k R Q) (d : q.ok k R Q) :
    instant R Q p q<rounds R Q :=
  bgrow (coord_lt (joined a.2.1 d.2.1 p.role)) a.2.2.1

theorem ask_lt (z : Setup k R J Q) (a : p.ok k R Q) (d : q.ok k R Q) :
    ask z p q<2*blocks R J := by
  rw [Nat.mul_comm]
  exact bgrow ((partition R Q z.stages).inside (ready a d)).1 a.2.2.2

theorem pin_joint (z : Setup k R J Q) (a : p.ok k R Q) (d : q.ok k R Q) :
    pinAt R (ask z p q/2/J)=joint p.mark q.mark p.role := by
  have joint_ok := joined a.2.1 d.2.1 p.role
  rw [ask,bdiv a.2.2.2,part_phase z.stages z.count (ready a d),instant,bdiv a.2.2.1,
    pinAt,Nat.mod_eq_of_lt (show coord R (joint p.mark q.mark p.role)<phases R
      from coord_lt joint_ok),coord_eq joint_ok]

theorem both_refs (z : Setup k R J Q) (sq : D*D=R) (a : p.ok k R Q) (d : q.ok k R Q)
    (b s : Nat) :
    beacon false k D b s J (pins z.width) (ask z p q) (per D p p.role)=
      Rated.Mixed.base k b s p.cell p.mark ∧
    beacon true k D b s J (pins z.width) (ask z p q) (per D q (1-p.role))=
      Rated.Mixed.base k b s q.cell q.mark := by
  have small := spare_ok a.2.1 p.role
  have end' := spare_ok d.2.1 (1-p.role)
  have e : ask z p q%2=p.role := bmod a.2.2.2 _
  have j := joint_pair p.mark q.mark a.2.2.2
  simp only [beacon,per,cube_face sq small,cube_face sq end',cube_stripe sq small,cube_stripe sq end',
    pins,pin_joint z a d,Bool.false_eq_true,if_false,if_true,e,j.1,j.2,and_self]

#print axioms both_refs
end Ticket.Fold

