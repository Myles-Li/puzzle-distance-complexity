-- 槽与微箱基准点的距离。无论各期采用哪四条线，总偏远槽数固定。
import sparse.FrameSeats
namespace Rated
open SlideCore SharedGrid Freight
open SharedLine (total total_const total_mono)
variable {k b R s Q d i j t a n N : Nat} {f : Nat → Nat}

def cornerAt (b s : Nat) (u v : Cell) : Cell :=
  (block b u.1 (v.1*s),block b u.2 (v.2*s))
def macroId (k i : Nat) := i%(k*k)
def minorId (k R i : Nat) := i/(k*k)%(R*R)
def seatRef (k b R s i : Nat) :=
  cornerAt b s (square k (macroId k i)) (square R (minorId k R i))

def localCount (k R s Q : Nat) := seats k R (min Q (nearCap s))
def spill (k b R s Q i : Nat) := if i<localCount k R s Q then 0 else 2*b

theorem slot_le (k R s Q : Nat) : localCount k R s Q≤seats k R Q :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))

theorem spill_charge (u : Assignment (seats k R Q) f) (b s : Nat) :
    total (seats k R Q) (fun j => spill k b R s Q (f j)) ≤
      (seats k R Q-localCount k R s Q)*(2*b) := by
  refine Nat.le_trans (inc_total u.2 (g:=id) (fun i hi => ⟨_,u.1 _ hi,rfl⟩)
    (spill k b R s Q)) ?_
  let L := localCount k R s Q
  let M := seats k R Q
  have h : L≤M := slot_le _ _ _ _
  change total M (spill k b R s Q) ≤ (M-L)*(2*b)
  have e := RatedLine.prefix_total L (M-L) (spill k b R s Q)
  rw [Nat.add_sub_of_le h] at e
  rw [e,←total_const (M-L) (2*b)]
  have z : total L (spill k b R s Q)=0 := by
    refine Eq.trans (SharedLine.total_change _ ?_) (SharedLine.zero_total _)
    exact fun _ hi => if_pos hi
  rw [z,Nat.zero_add]
  apply total_mono
  intro t _
  unfold spill
  split <;>omega

theorem Mesh.small (q : Mesh k b R s) (aR : a<R) : a*s<b := by
  have h := Nat.mul_le_mul_right s aR
  rw [Nat.succ_mul] at h
  have := q.size
  have := q.pitch
  have := q.depth
  omega

theorem Mesh.ref (q : Mesh k b R s) {u v : Cell} (h : inside k u) (g : inside R v) :
    inside (k*b) (cornerAt b s u v) :=
  ⟨bgrow h.1 (q.small g.1),bgrow h.2 (q.small g.2)⟩

theorem Mesh.chairRef (q : Mesh k b R s) (i : Nat) : inside (k*b) (seatRef k b R s i) :=
  q.ref (square_inside (Nat.mod_lt _ (Nat.mul_pos q.rows q.rows)))
    (square_inside (Nat.mod_lt _ (Nat.mul_pos q.residues q.residues)))

theorem base_box (x y : Nat) {u v w z : Nat} (hu : u<b) (hv : v<b) (hw : w<b) (hz : z<b) :
    dist (block b x u,block b y v) (block b x w,block b y z)≤2*b := by
  simp only [dist,block]
  omega

theorem Pool.deviation (w : Pool (b-4) R s Q) (q : Mesh k b R s) (p : Plane k b)
    (hi : i<seats k R Q) :
    dist (seatRef k b R s i) (chairMap w p i) ≤ 2*s+8+spill k b R s Q i := by
  let u := square k (i%(k*k))
  let v := square R (i/(k*k)%(R*R))
  let x := i/(k*k)
  have vR : inside R v := square_inside (Nat.mod_lt _ (Nat.mul_pos q.residues q.residues))
  have xV := (Nat.div_lt_iff_lt_mul (Nat.mul_pos q.rows q.rows)).mpr hi
  have z := w.valid.valid _ xV
  change dist (cornerAt b s u v)
    (place p.h (block (b-4) u.1 (w.get x).1),place p.v (block (b-4) u.2 (w.get x).2)) ≤ _
  rw [p.h.here _ z.1,p.v.here _ z.2]
  have L := (Rated.rows p.h u.1).near (w.get x).1
  have C := (Rated.rows p.v u.2).near (w.get x).2
  unfold spill
  split
  · rename_i small
    have lt : x<min Q (nearCap s)*(R*R) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos q.rows q.rows)).mpr small
    have pos := Nat.mul_pos q.residues q.residues
    have cap := Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).mpr lt)
      (Nat.min_le_right _ _)
    have s0 : 0<s := by have := q.pitch;omega
    have r := (Nat.div_lt_iff_lt_mul s0).mpr cap
    have c := Nat.mod_lt (x/(R*R)) s0
    have := Nat.zero_le (x/(R*R)/s)
    have := Nat.zero_le (x/(R*R)%s)
    have := q.pitch
    have eq : w.get x = (block s v.1 (24+x/(R*R)/s),block s v.2 (x/(R*R)%s)) := w.near _ lt
    rw [eq] at L C ⊢
    simp only [dist,cornerAt,block] at L C ⊢
    omega
  have l := q.small vR.1
  have t := q.small vR.2
  have z1 : (w.get x).1 < b-4 := z.1
  have z2 : (w.get x).2 < b-4 := z.2
  have m := p.h.plug u.1 z1
  have n := p.v.plug u.2 z2
  have := Nat.zero_le (v.1*s)
  have := Nat.zero_le (v.2*s)
  exact Nat.le_trans (base_box _ _ l t m n) (Nat.le_add_left _ _)

#print axioms Pool.deviation
#print axioms spill_charge
end Rated
