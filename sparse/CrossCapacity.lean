-- 按小段内的基本轮号和自由坐标双重编号，直接给出每箱每角色的到达上限。
import sparse.CrossPlan
import sparse.TicketCoverage
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Leg ending)
open RatedLine (span)
variable {f : Cuts G Z}

def Cuts.width (f : Cuts G Z) (t : Nat) := f.start (t+1)-f.start t

def Cuts.events (f : Cuts G Z) (k R t : Nat) := f.tick k R (t+1)-f.tick k R t

theorem Cuts.step (f : Cuts G Z) (k R t : Nat) :
    f.tick k R t+f.events k R t=f.tick k R (t+1) :=
  Nat.add_sub_of_le (f.tick_up k R _ _ (Nat.le_succ _))

theorem Cuts.top (f : Cuts G Z) (k R : Nat) (tz : t<Z) :
    f.tick k R (t+1)≤live k R G :=
  Nat.le_trans (f.tick_up k R _ _ tz) (Nat.le_of_eq (f.tick_last k R))

theorem burst_cap (g : Full k R G) (len : N=live k R G) (space : N≤M)
    (z : Perm M) (place : ∀ i, i<N → z i<N)
    (times : ∀ i, i<N → f.part (decode k R (z i)).burst=f.part (i/(batch k R)))
    (E : Nat → Leg) (r t y : Nat) (site : Cell) (xG : x<Z)
    (matchEnd : ∀ i, i<N → 0<ending E r t y i →
      (decode k R (z i)).owner=t ∧ (decode k R (z i)).cell=site) :
    span (f.tick k R x) (f.events k R x) (ending E r t y) ≤ f.width x*R := by
  let pos := fun i => f.tick k R x+i
  let pt := fun i => decode k R (z (pos i))
  have low (i) : f.tick k R x≤pos i := Nat.le_add_right _ _
  have upper (i) (hi : i<f.events k R x) : pos i<f.tick k R (x+1) :=
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hi _) (f.step k R x)
  have ok (i) (hi : i<f.events k R x) : pos i<N :=
    Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le (upper i hi) (f.top k R xG)) len.symm
  have info (i) (hi : i<f.events k R x) : f.start x≤(pt i).burst ∧
      (pt i).burst<f.start (x+1) ∧ (pt i).serial<R := by
    have p := times _ (ok _ hi)
    have eq : f.part (pos i/batch k R)=x := (f.burst g xG).mpr ⟨low i,upper i hi⟩
    have s := (f.window xG).mp (p.trans eq)
    exact ⟨s.1,s.2,(g.stub (Nat.lt_of_lt_of_eq (place _ (ok _ hi)) len)).2.2.1⟩
  apply SharedLine.finite_inj _ _ _ (fun j => block R ((pt j).burst-f.start x) (pt j).serial)
  · intro i _;unfold ending;split <;>omega
  · intro i hi _
    have w := info i hi
    exact bgrow (by unfold Cuts.width;omega) w.2.2
  intro i j hi hj u v eq
  have a := matchEnd _ (ok _ hi) u
  have b := matchEnd _ (ok _ hj) v
  have d := info _ hi
  have e := info _ hj
  have num := congrArg (fun a => a%R) eq
  have ix := congrArg (fun a => a/R) eq
  simp only [bmod d.2.2,bmod e.2.2] at num
  simp only [bdiv d.2.2,bdiv e.2.2] at ix
  have time : (pt i).burst=(pt j).burst := by omega
  have e := one_stub time (a.1.trans b.1.symm) num (a.2.trans b.2.symm)
  have p := z.sep _ _ (Nat.lt_of_lt_of_le (ok _ hi) space)
    (Nat.lt_of_lt_of_le (ok _ hj) space) (stub_unique e)
  dsimp only [pos] at p;omega

namespace Tour
variable (w : Tour f k R N M) (seq : Nat → Pin R)

noncomputable def oneWay (J i : Nat) := (w.arc i).initial (seq (stream f k R J i)) k
noncomputable def otherWay (J i : Nat) := (w.arc i).final (seq (stream f k R J i)) k

theorem h_cap (xG : x<Z) (r t y J : Nat) :
    span (f.tick k R x) (f.events k R x) (ending (w.oneWay seq J) r t y) ≤ f.width x*R := by
  apply burst_cap w.data w.size w.space w.left w.inLeft w.times _ _ _ _ (rot t (r,y)) xG
  intro i _ u
  unfold ending at u
  split at u
  · rename_i h
    simp only [oneWay,Arc.initial,arc,fromSeat] at h
    split at h
    · rename_i p
      rw [←h.2.1,rot,if_pos p]
      exact ⟨rfl,Prod.ext h.1 h.2.2⟩
    rename_i p
    rw [←h.2.1,rot,if_neg p]
    exact ⟨rfl,Prod.ext h.2.2 h.1⟩
  omega

theorem v_cap (xG : x<Z) (r t y J : Nat) :
    span (f.tick k R x) (f.events k R x) (ending (w.otherWay seq J) r t y) ≤ f.width x*R := by
  apply burst_cap w.data w.size w.space w.right w.inRight w.last _ _ t _ (rot t (y,r)) xG
  intro i hi u
  unfold ending at u
  split at u
  · rename_i h
    simp only [otherWay,Arc.final,arc,fromSeat,toSeat,w.same i hi] at h
    split at h
    · rename_i p
      rw [←h.2.1,rot,if_pos p]
      exact ⟨rfl,Prod.ext h.2.2 h.1⟩
    rename_i p
    rw [←h.2.1,rot,if_neg p]
    exact ⟨rfl,Prod.ext h.1 h.2.2⟩
  omega

#print axioms h_cap
#print axioms v_cap
end Tour
end Ticket.Fold

