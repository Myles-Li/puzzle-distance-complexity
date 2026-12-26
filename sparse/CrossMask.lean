-- 对普通槽按五个下标分解求和。角色、截断序号只在源端限制，目标端不限制原角色。
import sparse.CrossWindow
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Cell} {U V : Cell → Prop}

open Rated (macroId minorId seats)
open Rated (Mesh cornerAt)

open SharedLine (transpose)

variable {L : Nat}
noncomputable def weighted (k R Q : Nat) (P : Slip → Prop) :=
  total (quota k R Q) (fun i => indicator (P (read k R i)))

theorem read_sum (k R Q : Nat) (F : Slip → Nat) :
    total (quota k R Q) (fun i => F (read k R i)) =
      total Q (fun j => total 2 (fun r => R * total (R*R) (fun x => total (k*k)
        (fun c => F ⟨square k c,square R x,j,r⟩)))) := by
  unfold quota seats quantity
  rw [split_index,split_index,split_index,split_index]
  apply total_change
  intro j _
  apply total_change
  intro r r2
  conv => rhs;rw [←total_const R]
  apply total_change
  intro s sr
  apply total_change
  intro x xr
  apply total_change
  intro c ck
  simp only [read,macroId,minorId,bdiv ck,bmod ck,bmod xr,bdiv xr,bdiv sr,bdiv r2,bmod r2]

theorem along_axis (sq : D*D=R) (k : Nat) (xr : x<R) (r : Nat) (U : Cell → Prop) :
    total (R*R) (fun j => total (k*k) (fun c =>
      indicator (fixed (square R j) r=x ∧ U (cube D (square k c) (spare (square R j) r))))) =
      cells (k*D) U := by
  rw [split_square R (fun p => total (k*k) (fun c =>
      indicator (fixed p r=x ∧ U (cube D (square k c) (spare p r)))))]
  by_cases e : r=0
  · simp only [fixed,spare,if_pos e,conjunction,total_mul,cube_sum sq k U]
    rw [total_right,point _ xr,Nat.one_mul]
  simp only [fixed,spare,if_neg e,conjunction,total_mul]
  have w (t : Nat) : total R (fun j => indicator (j=x)*
      total (k*k) (fun c => indicator (U (cube D (square k c) t)))) =
      total (k*k) (fun c => indicator (U (cube D (square k c) t))) := by
    rw [total_right,point _ xr,Nat.one_mul]
  simp only [w,cube_sum sq k U]

def stampMask (D r x : Nat) (U : Cell → Prop) (p : Slip) :=
  fixed p.mark r=x ∧ U (per D p r)
def leftMask (f : Cuts G Z) (D Q J t r L x : Nat) (U : Cell → Prop) (p : Slip) :=
  p.role=r ∧ f.filter Q J t L p.index ∧ stampMask D r x U p

theorem left_count (sq : D*D=R) (k : Nat) (nj : 0<J) (tz : t<blocks R J)
    (lw : L≤(partition R Q nj).width t) (r2 : r<2) (xr : x<R) (U : Cell → Prop) :
    weighted k R Q (leftMask (partition R Q nj) D Q J t r L x U)=R*L*cells (k*D) U := by
  let f := partition R Q nj
  rw [weighted,read_sum k R Q (fun p => indicator (leftMask f D Q J t r L x U p))]
  have e (j q : Nat) :
      total (R*R) (fun y => total (k*k) (fun c =>
      indicator (leftMask f D Q J t r L x U ⟨square k c,square R y,j,q⟩))) =
      indicator (q=r) * (indicator (f.filter Q J t L j) * cells (k*D) U) := by
    simp only [leftMask,conjunction,total_mul]
    rw [←along_axis sq k xr r U]
    simp only [stampMask,per,conjunction,total_mul]
  simp only [e,total_mul]
  simp only [total_right,point _ r2,Nat.one_mul,f,filter_count nj tz lw,Nat.mul_assoc]

theorem right_count (sq : D*D=R) (k Q r : Nat) (xr : x<R) (U : Cell → Prop) :
    weighted k R Q (stampMask D r x U)=quantity R Q*cells (k*D) U := by
  rw [weighted,read_sum k R Q (fun p => indicator (stampMask D r x U p))]
  simp only [stampMask,per,along_axis sq k xr r U,total_const,quantity,Nat.mul_assoc]

#print axioms left_count
#print axioms right_count
end Ticket.Fold

