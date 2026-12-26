-- 每个时段只固定行、列各一个余类。用未采用的那个固定坐标补齐普通座位的序号。
import sparse.CrossPartition
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (seatRef macroId minorId Assignment cornerAt)

def pinAt (R t : Nat) := square R (t%(phases R))
def pins (r : 0<R) (t : Nat) : Pin R :=
  ⟨pinAt R t,square_inside (Nat.mod_lt _ (Nat.mul_pos r r))⟩

def residue (w : Cell) (t x : Nat) := if t=0 then (w.1,x) else (x,w.2)
def spare (w : Cell) (t : Nat) := if t=0 then w.2 else w.1
def minor (R Q : Nat) (q : Stub) := residue (pinAt R (q.burst/Q)) q.owner q.serial
def extra (R Q : Nat) (q : Stub) := spare (pinAt R (q.burst/Q)) q.owner

def place (k R Q : Nat) (q : Stub) :=
  let serial := block R (block 2 (q.burst%Q) q.owner) (extra R Q q)
  block (k*k) (block (R*R) serial (coord R (minor R Q q))) (coord k q.cell)
def slot (k R Q i : Nat) := place k R Q (decode k R i)

theorem residue_ok (z : Setup k R J Q) (e : q.valid k R (rounds R Q)) :
    inside R (minor R Q q) ∧ extra R Q q<R := by
  have a : inside R (pinAt R (q.burst/Q)) := (pins z.width _).good
  simp only [minor,extra,residue,spare]
  split
  · exact ⟨⟨a.1,e.2.2.1⟩,a.2⟩
  exact ⟨⟨e.2.2.1,a.2⟩,a.1⟩

theorem pin_recover {p q : Cell} (r : Nat)
    (eq : residue p r x=residue q r y) (id : spare p r=spare q r) : p=q ∧ x=y := by
  unfold residue at eq
  unfold spare at id
  by_cases z : r=0
  · simp only [if_pos z,Prod.mk.injEq] at eq id
    exact ⟨Prod.ext eq.1 id,eq.2⟩
  simp only [if_neg z,Prod.mk.injEq] at eq id
  exact ⟨Prod.ext id eq.2,eq.1⟩

theorem phase_id (u : t<phases R) : coord R (pinAt R t)=t := by
  rw [pinAt,Nat.mod_eq_of_lt u,square_eq]

theorem place_lt (z : Setup k R J Q) (e : q.valid k R (rounds R Q)) :
    place k R Q q<quota k R Q := by
  obtain ⟨min,ex⟩ := residue_ok z e
  have y := bgrow (Nat.mod_lt q.burst z.count) e.2.1
  exact bgrow (bgrow (bgrow y ex) (coord_lt min)) (coord_lt e.2.2.2)

theorem place_eq (z : Setup k R J Q) (u : q.valid k R (rounds R Q))
    (v : p.valid k R (rounds R Q)) (eq : place k R Q q=place k R Q p) : q=p := by
  obtain ⟨qm,qx⟩ := residue_ok z u
  obtain ⟨pm,px⟩ := residue_ok z v
  obtain ⟨a,cell⟩ := unpack (coord_lt u.2.2.2) (coord_lt v.2.2.2) eq
  obtain ⟨a,mi⟩ := unpack (coord_lt qm) (coord_lt pm) a
  obtain ⟨a,extra⟩ := unpack qx px a
  obtain ⟨rem,role⟩ := unpack u.2.1 v.2.1 a
  have hit : minor R Q q=minor R Q p :=
    (coord_eq qm).symm.trans ((congrArg (square R) mi).trans (coord_eq pm))
  unfold minor at hit
  unfold Fold.extra at extra
  rw [role] at hit extra
  obtain ⟨phase,serial⟩ := pin_recover p.owner hit extra
  have time := congrArg (coord R) phase
  rw [phase_id ((Nat.div_lt_iff_lt_mul z.count).mpr u.1),
    phase_id ((Nat.div_lt_iff_lt_mul z.count).mpr v.1)] at time
  have burst := bmake q.burst Q
  rw [rem,time,bmake] at burst
  exact one_stub burst.symm role serial
    ((coord_eq u.2.2.2).symm.trans ((congrArg (square k) cell).trans (coord_eq v.2.2.2)))

theorem Setup.data (z : Setup k R J Q) (hi : i<quota k R Q) :
    (decode k R i).valid k R (rounds R Q) :=
  z.full.stub (Nat.lt_of_lt_of_eq hi (lengths k R Q))

theorem Setup.slots (z : Setup k R J Q) : Assignment (quota k R Q) (slot k R Q) :=
  ⟨fun _ hi => place_lt z (z.data hi),
    fun _ _ hi hj e => stub_unique (place_eq z (z.data hi) (z.data hj) e)⟩

#print axioms Setup.slots
end Ticket.Fold

