-- 把小段、角色、票号和大箱一一编码。保留低位按行优先扫描大箱。
import sparse.MeshFinal
import sparse.MatchBoard
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch
variable {k W G i j t x y r l M : Nat}

structure Stub where
  burst : Nat
  owner : Nat
  serial : Nat
  cell : Cell

def Stub.valid (q : Stub) (k W G : Nat) :=
  q.burst<G ∧ q.owner<2 ∧ q.serial<W ∧ inside k q.cell
def line (k W : Nat) := W*(k*k)
def batch (k W : Nat) := 2*line k W
def live (k W G : Nat) := G*batch k W
def coord (k : Nat) (p : Cell) := block k p.1 p.2
def Stub.code (q : Stub) (k W : Nat) :=
  block (batch k W) q.burst
    (block (line k W) q.owner (block (k*k) q.serial (coord k q.cell)))
def decode (k W i : Nat) : Stub :=
  let x := i%(batch k W)
  let y := x%(line k W)
  ⟨i/(batch k W),x/(line k W),y/(k*k),square k (y%(k*k))⟩

def odd (q : Stub) : Stub := {q with owner:=1-q.owner}
structure Full (k W G : Nat) : Prop where
  kpos : 0<k
  wpos : 0<W
  gpos : 0<G

variable {q p : Stub} {a : Cell}

theorem coord_lt (h : inside k a) : coord k a<k*k := bgrow h.1 h.2
theorem coord_eq (h : inside k a) : square k (coord k a)=a := by
  simp only [square,coord,bdiv h.2,bmod h.2]
theorem square_eq (k i : Nat) : coord k (square k i)=i := bmake _ _

theorem Stub.inBounds (v : q.valid k W G) : q.code k W<live k W G :=
  bgrow v.1 (bgrow v.2.1 (bgrow v.2.2.1 (coord_lt v.2.2.2)))

theorem Stub.round (v : q.valid k W G) : decode k W (q.code k W)=q := by
  have h := coord_lt v.2.2.2
  have l := bgrow v.2.2.1 h
  have r := bgrow v.2.1 l
  simp only [decode,code,line,batch,bmod r,bdiv r,bmod l,bdiv l,bmod h,bdiv h,coord_eq v.2.2.2]

theorem coded (k W i : Nat) : (decode k W i).code k W=i := by
  simp only [decode,Stub.code,square_eq,bmake]

theorem Full.linePos (a : Full k W G) : 0<line k W :=
  Nat.mul_pos a.wpos (Nat.mul_pos a.kpos a.kpos)
theorem Full.batchPos (a : Full k W G) : 0<batch k W := Nat.mul_pos (by decide) a.linePos
theorem Full.livePos (a : Full k W G) : 0<live k W G := Nat.mul_pos a.gpos a.batchPos

theorem Full.stub (a : Full k W G) (hi : i<live k W G) : (decode k W i).valid k W G := by
  have p := Nat.mul_pos a.kpos a.kpos
  exact ⟨(Nat.div_lt_iff_lt_mul a.batchPos).mpr hi,
    (Nat.div_lt_iff_lt_mul a.linePos).mpr (Nat.mod_lt _ a.batchPos),
    (Nat.div_lt_iff_lt_mul p).mpr (Nat.mod_lt _ a.linePos),
    square_inside (Nat.mod_lt _ p)⟩

theorem stub_unique (eq : decode k W i=decode k W j) : i=j := by
  have := congrArg (fun q => q.code k W) eq
  simpa only [coded] using this

theorem odd_ok (v : q.valid k W G) : (odd q).valid k W G :=
  ⟨v.1,by change 1-q.owner<2;omega,v.2.2⟩

theorem twice (v : q.valid k W G) : odd (odd q)=q := by
  have r := v.2.1
  simp only [odd,show 1-(1-q.owner)=q.owner by omega]

def mate (k W G i : Nat) :=
  if i<live k W G then (odd (decode k W i)).code k W else i

theorem mate_at (a : Full k W G) (hi : i<live k W G) :
    mate k W G i<live k W G ∧ decode k W (mate k W G i)=odd (decode k W i) := by
  have v := odd_ok (a.stub hi)
  rw [mate,if_pos hi]
  exact ⟨Stub.inBounds v,Stub.round v⟩

theorem mate_sq (a : Full k W G) (i : Nat) : mate k W G (mate k W G i)=i := by
  by_cases hi : i<live k W G
  · obtain ⟨m,e⟩ := mate_at a hi
    rw [mate,if_pos m,e,twice (a.stub hi),coded]
  simp only [mate,if_neg hi]

theorem mate_low (a : Full k W G) (fit : live k W G≤M) (hi : i<M) : mate k W G i<M := by
  by_cases h : i<live k W G
  · exact Nat.lt_of_lt_of_le (mate_at a h).1 fit
  simpa only [mate,if_neg h] using hi

def mates (a : Full k W G) (fit : live k W G≤M) : Perm M where
  get := mate k W G
  valid := fun _ hi => mate_low a fit hi
  sep := fun i j _ _ e => by simpa only [mate_sq a] using congrArg (mate k W G) e
  full := fun _ hi => ⟨_,mate_low a fit hi,mate_sq a _⟩

#print axioms mates
end Ticket
