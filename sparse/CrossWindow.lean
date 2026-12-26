-- 静态箱键的容量随小段宽度改变。下面按真实段首、段尾精确计数，允许宽度为零。
import sparse.CrossSum
import sparse.RegionMass
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Cell} {U V : Cell → Prop}

open Rated (macroId minorId seats)
open Rated (Mesh cornerAt)

open SharedLine (transpose)

variable {L : Nat}

theorem window_size (hi : a+L≤M) :
    total M (fun j => indicator (a≤j ∧ j<a+L)) = L := by
  have add : total M (fun j => indicator (j<a)) +
      total M (fun j => indicator (a≤j ∧ j<a+L)) =
      total M (fun j => indicator (j<a+L)) := by
    rw [←total_add]
    apply total_change
    intro j _
    by_cases x : j<a
    · rw [yes x,no (show ¬(a≤j ∧ j<a+L) by omega),yes (show j<a+L by omega)]
    rw [no x,Nat.zero_add];exact same_indicator (by omega)
  rw [serial_count hi,serial_count (show a≤M by omega)] at add
  omega

variable (f : Cuts G Z)
theorem Cuts.span (t : Nat) : f.start t+f.width t=f.start (t+1) :=
  Nat.add_sub_of_le (f.asc t (t+1) (Nat.le_succ t))

theorem Cuts.count (tz : t<Z) : total G (fun j => indicator (f.part j=t))=f.width t := by
  have high := f.asc (t+1) Z tz
  rw [f.last] at high
  refine Eq.trans (total_change _ ?_) (window_size (show f.start t+f.width t≤G by rw [f.span];exact high))
  intro i _
  rw [f.span]
  exact same_indicator (f.window tz)

def Cuts.filter (f : Cuts G Z) (Q J t L j : Nat) :=
  let x := block Q (t/J) j
  f.part x=t ∧ x-f.start t<L

theorem window_inside (nj : 0<J) (Q R t : Nat) :
    (t/J)*Q≤(partition R Q nj).start t ∧
    (partition R Q nj).start (t+1)≤(t/J)*Q+Q := by
  let f := partition R Q nj
  have tw (r : Nat) : f.start (r*J)=r*Q := divided nj _ _
  have lo := f.asc (t/J*J) t (Nat.div_mul_le_self t J)
  have hi := f.asc (t+1) ((t/J+1)*J) (by
    have := Nat.div_add_mod t J
    have := Nat.mod_lt t nj
    rw [Nat.succ_mul,Nat.mul_comm (t/J)];omega)
  rw [tw] at lo hi
  rw [Nat.succ_mul] at hi
  exact ⟨lo,hi⟩

theorem filter_count (nj : 0<J) (tz : t<blocks R J) (lw : L≤(partition R Q nj).width t) :
    total Q (fun j => indicator ((partition R Q nj).filter Q J t L j))=L := by
  obtain ⟨lo,hi⟩ := window_inside nj Q R t
  have e := (partition R Q nj).span t
  refine Eq.trans (total_change _ ?_)
    (window_size (show (partition R Q nj).start t - t/J*Q + L≤Q by omega))
  intro j _
  apply same_indicator
  dsimp only [Cuts.filter,block]
  rw [(partition R Q nj).window tz]
  omega

theorem total_right (n d : Nat) (f : Nat → Nat) :
    total n (fun j => f j*d)=total n f*d := by simp only [Nat.mul_comm _ d,total_mul]

theorem Atlas.actual (z : Atlas k D R G Z) (fit : live k R G≤M)
    (u : Offers (k*D) Z) (post : Bool) (p : Pieces (k*D) h) {C : Cell}
    (ih : i≤h) (tz : t<Z) (r2 : r<2) (v : inside (p.row i) C) :
    z.f.width t*cells (k*D) (p.members i C) ≤
      total M (places (z.tree u p M post) i (p.node i t r C)) := by
  let F := fun q : Stub => indicator (z.f.part q.burst=t ∧ q.owner=r ∧
    p.members i C (cube D q.cell q.serial))
  have sum : total (live k R G) (fun x => F (decode k R x))=
      z.f.width t*cells (k*D) (p.members i C) := by
    rw [stub_sum]
    simp only [F,conjunction,total_mul,cube_sum z.sq k (p.members i C)]
    simp only [total_right,point _ r2,Nat.one_mul,z.f.count tz]
  rw [←sum]
  refine Nat.le_trans (total_mono (live k R G) ?_) (RatedLine.prefix_le _ fit)
  intro x hx
  by_cases active : z.f.part (decode k R x).burst=t ∧ (decode k R x).owner=r ∧
      p.members i C (cubeAt k D R x)
  · have eq : group z.f k R x=block 2 t r := by
      rw [group,if_pos hx,date,Ticket.stamp,if_pos hx,active.1,active.2.1]
    have yesPlace := (p.node_iff (x:=group z.f k R x) ih tz r2 v
      (z.seat_ok x)).mpr ⟨eq,active.2.2⟩
    rw [places,if_pos (show (z.tree u p M post).seat i x=p.node i t r C from yesPlace)]
    exact Nat.le_of_eq (yes active)
  exact Nat.le_trans (Nat.le_of_eq (no active)) (Nat.zero_le _)

#print axioms filter_count
#print axioms Atlas.actual
end Ticket.Fold

