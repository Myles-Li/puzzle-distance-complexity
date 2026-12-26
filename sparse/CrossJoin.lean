-- 提议属于给定实组且序号受限，当且仅当源端与目标端分别落在两个静态筛选集。
import sparse.CrossMask
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Slip}

open Rated (macroId minorId seats)
open Rated (Mesh cornerAt)

variable {L : Nat} {U V : Cell → Prop}
theorem request_iff (z : Setup k R J Q) (a : p.ok k R Q) (d : q.ok k R Q)
    (tz : t<blocks R J) (r2 : r<2) (L : Nat) :
    ask z p q=block 2 t r ∧ instant R Q p q-(partition R Q z.stages).start t<L ↔
    p.role=r ∧ (partition R Q z.stages).filter Q J t L p.index ∧
      fixed p.mark r=fixed (pinAt R (t/J)) r ∧
      fixed q.mark (1-r)=fixed (pinAt R (t/J)) (1-r) := by
  have low := (Nat.div_lt_iff_lt_mul z.stages).mpr (show t<phases R*J from tz)
  rw [←joint_iff _ _ _ r2]
  constructor
  · rintro ⟨same,short⟩
    obtain ⟨date,role⟩ := unpack a.2.2.2 r2 same
    have joint := pin_joint z a d
    rw [same,bdiv r2] at joint
    refine ⟨role,?_,by rw [←role,joint]⟩
    have tm : instant R Q p q=block Q (t/J) p.index := by
      rw [instant,←joint,phase_id low]
    rw [tm] at date short
    exact ⟨date,short⟩
  rintro ⟨role,window,match'⟩
  have tm : instant R Q p q=block Q (t/J) p.index := by
    rw [instant,role,match',phase_id low]
  simp only [ask,tm,role,window.1,window.2,and_self]

theorem mask_pair (z : Setup k R J Q) (a : p.ok k R Q) (d : q.ok k R Q)
    (tz : t<blocks R J) (r2 : r<2) (D L : Nat) (U V : Cell → Prop) :
    leftMask (partition R Q z.stages) D Q J t r L (fixed (pinAt R (t/J)) r) U p ∧
      stampMask D (1-r) (fixed (pinAt R (t/J)) (1-r)) V q ↔
      (ask z p q=block 2 t r ∧ instant R Q p q-(partition R Q z.stages).start t<L) ∧
      U (per D p p.role) ∧ V (per D q (1-p.role)) := by
  rw [request_iff z a d tz r2 L]
  constructor
  · rintro ⟨⟨role,part,start,first⟩,stop,last⟩
    rw [role]
    exact ⟨⟨rfl,part,start,stop⟩,first,last⟩
  rintro ⟨⟨role,part,start,stop⟩,first,last⟩
  rw [role] at first last
  exact ⟨⟨role,part,start,first⟩,stop,last⟩

#print axioms mask_pair
end Ticket.Fold

