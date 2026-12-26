-- 每一个实区域键都能解成小段、角色和小区域。该键至少有票数乘区域内大箱数个位次。
import sparse.FilterProtect
namespace Ticket.Pieces
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
  {p q : Cell} {T : Tree M h}
variable (f : Pieces k h)

def node (i t r : Nat) (p : Cell) := block (f.area i) (block 2 t r) (coord (f.row i) p)
def members (i : Nat) (p q : Cell) := f.reduce i q=p

theorem area_pos (pk : 0<k) (ih : i≤h) : 0<f.area i := by
  have e := f.square i ih
  have u := Nat.pos_of_mul_pos_right (show 0<f.row i*f.side i by omega)
  exact Nat.mul_pos u u

theorem describe (pk : 0<k) (ih : i≤h) (e : x<f.extent G i) :
    ∃ t r p, t<G ∧ r<2 ∧ inside (f.row i) p ∧ f.node i t r p=x := by
  have a := f.area_pos pk ih
  have g := (Nat.div_lt_iff_lt_mul a).mpr e
  have b := square_inside (show x%f.area i<f.row i*f.row i from Nat.mod_lt _ a)
  refine ⟨x/f.area i/2,x/f.area i%2,_,by omega,by omega,b,?_⟩
  rw [node,square_eq,bmake,bmake]

theorem node_low (tg : t<G) (r2 : r<2) (v : inside (f.row i) p) :
    f.node i t r p<f.extent G i := by
  have z : block 2 t r<2*G := by rw [Nat.mul_comm 2 G];exact bgrow tg r2
  exact bgrow z (coord_lt v)

theorem node_iff (ih : i≤h) (tg : t<G) (r2 : r<2) (v : inside (f.row i) p)
    (qk : inside k q) :
    f.key G i x q=f.node i t r p ↔
      x=block 2 t r ∧ f.members i p q := by
  have z : block 2 t r<2*G := by rw [Nat.mul_comm 2 G];exact bgrow tg r2
  constructor
  · intro e
    by_cases xg : x<2*G
    · rw [key,if_pos xg] at e
      obtain ⟨eq,h⟩ := unpack (coord_lt (f.valid ih qk)) (coord_lt v) e
      exact ⟨eq,(coord_eq (f.valid ih qk)).symm.trans
        ((congrArg (Freight.square (f.row i)) h).trans (coord_eq v))⟩
    rw [key,if_neg xg] at e
    have := f.node_low tg r2 v
    omega
  rintro ⟨same,yes⟩
  unfold members at yes
  rw [key,same,if_pos z,yes]
  rfl

theorem each_group (tg : t<G) (r2 : r<2) :
    total G (fun i => total 2 (fun j => indicator (i=t ∧ j=r)))=1 := by
  simp only [conjunction,total_mul,point _ r2,Nat.mul_one,point _ tg]

theorem actualSeats (d : Full k W G) (fit : live k W G≤M)
    (u : Offers k G) (post : Bool)
    (ih : i≤h) (tg : t<G) (r2 : r<2) (v : inside (f.row i) p) :
    W*cells k (f.members i p)≤total M (places (u.tree d f M post) i (f.node i t r p)) := by
  let F := fun q : Stub => indicator ((q.burst=t ∧ q.owner=r) ∧ q.serial<W ∧ f.members i p q.cell)
  have sum : total (live k W G) (fun x => F (decode k W x))=W*cells k (f.members i p) := by
    rw [stub_sum]
    have mul (n : Nat) (g : Nat → Nat) (a : Nat) :
        total n (fun j => g j*a)=total n g*a := by simp only [Nat.mul_comm _ a,total_mul]
    simp only [F,conjunction,total_mul,mul,serial_count (Nat.le_refl W),
      point _ tg,point _ r2,Nat.one_mul,Nat.mul_one,cells]
  rw [←sum]
  refine Nat.le_trans (total_mono (live k W G) ?_) (RatedLine.prefix_le _ fit)
  intro x hx
  by_cases active : ((decode k W x).burst=t ∧ (decode k W x).owner=r) ∧
      (decode k W x).serial<W ∧ f.members i p (decode k W x).cell
  · have eq : grp k W G x=block 2 t r := by rw [grp,if_pos hx,active.1.1,active.1.2]
    have loc : f.members i p (seatCell k W G x) := by rw [seatCell,if_pos hx];exact active.2.2
    have yesPlace := (f.node_iff (x:=grp k W G x) ih tg r2 v (d.seat_ok x)).mpr ⟨eq,loc⟩
    rw [places,if_pos (show (u.tree d f M post).seat i x=f.node i t r p from yesPlace)]
    exact Nat.le_of_eq (yes active)
  dsimp only [F];rw [no active];exact Nat.zero_le _

#print axioms actualSeats
end Ticket.Pieces
