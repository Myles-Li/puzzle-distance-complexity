-- 两个不同粗秩之间用箱宽支付。相同粗秩在同箱同角色内，只按自由坐标差和微箱宽度收费。
import sparse.CrossRank
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Mesh cornerAt)

theorem coarse (a : Mesh k b R s) {X Y : Cell} (cx : inside R X) (cy : inside R Y)
    (u : q.valid k R G) (v : p.valid k R G) (le : q.rank k<p.rank k) :
    dist (cornerAt b s q.cell X) (cornerAt b s p.cell Y)≤3*b*(p.rank k-q.rank k) := by
  by_cases far : 2*k≤p.rank k-q.rank k
  · have y := dist_cap (a.ref u.2.2.2 (cx)) (a.ref v.2.2.2 (cy))
    refine Nat.le_trans y ?_
    have w := Nat.mul_le_mul_left b far
    rw [Nat.mul_left_comm b 2,Nat.mul_comm b k] at w
    rw [Nat.mul_assoc]
    omega
  obtain ⟨_,row,col,amount,_⟩ := close_ranks a.rows u v (Nat.le_of_lt le) (by omega)
  have u1 := a.small (cx).1
  have v1 := a.small (cy).1
  have u2 := a.small (cx).2
  have v2 := a.small (cy).2
  have x : q.cell.2*b≤p.cell.2*b := Nat.mul_le_mul_right b col
  have y : p.cell.2*b≤(p.rank k-q.rank k)*b+q.cell.2*b := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right b (by omega)
  have price := Nat.mul_le_mul_right b (show 1≤p.rank k-q.rank k by omega)
  rw [Nat.one_mul] at price
  rw [Nat.mul_assoc,Nat.mul_comm b]
  simp only [cornerAt,block,dist,row]
  have a1 := Nat.zero_le ((X).1*s)
  have a2 := Nat.zero_le ((Y).1*s)
  have a3 := Nat.zero_le ((X).2*s)
  have a4 := Nat.zero_le ((Y).2*s)
  omega


theorem lift_price (size : b≤2*R*s) (le : i<j) (xR : x<R) :
    3*b*(j-i) ≤ 6*s*(block (2*R) j y-block (2*R) i x) := by
  have a : R*i+R*(j-i)=R*j := by rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt le)]
  have l := Nat.mul_le_mul_left R (show 1≤j-i by omega)
  rw [Nat.mul_one] at l
  have t := Nat.mul_le_mul_right (j-i) size
  have p : R*(j-i)≤block (2*R) j y-block (2*R) i x := by
    unfold block
    rw [Nat.mul_comm i (2*R),Nat.mul_comm j (2*R),Nat.mul_assoc,Nat.mul_assoc]
    omega
  have z := Nat.mul_le_mul_left s p
  rw [Nat.mul_comm (2*R) s,Nat.mul_assoc,Nat.mul_assoc 2 R,Nat.mul_left_comm s 2] at t
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem fine_norm (xy : x≤y) (k b s i : Nat) :
    norm (block b i (squash k i x*s)) (block b i (squash k i y*s)) ≤ 6*s*(y-x) := by
  have h := Nat.mul_le_mul_left s xy
  have a : s*x+s*(y-x)=s*y := by rw [←Nat.mul_add,Nat.add_sub_of_le xy]
  rw [Nat.mul_assoc]
  unfold norm block squash
  split <;>simp only [Nat.zero_mul,Nat.mul_comm x s,Nat.mul_comm y s] <;>omega

variable (f : Cuts G Z) (pins : Nat → Pin R)
noncomputable def labelAt (q : Stub) :=
  let pin := (pins (f.part q.burst)).atPoint
  if q.owner=0 then (pin.1,q.serial) else (q.serial,pin.2)
noncomputable def home (k b s : Nat) (q : Stub) :=
  base k b s q.cell (labelAt f pins q)

theorem label_ok (v : q.valid k R G) : inside R (labelAt f pins q) := by
  have w := (pins (f.part q.burst)).good
  simp only [labelAt]
  split
  · exact ⟨w.1,v.2.2.1⟩
  exact ⟨v.2.2.1,w.2⟩

theorem fine (u : q.valid k R G) (v : p.valid k R G)
    (eq : (core f q).rank k=(core f p).rank k) (le : number f k R q≤number f k R p) :
    dist (home f pins k b s q) (home f pins k b s p) ≤ 6*s*(number f k R p-number f k R q) := by
  have kp : 0<k := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2.2.2.1
  obtain ⟨same,_,_,_,imp⟩ := close_ranks kp (core_ok f u) (core_ok f v) (Nat.le_of_eq eq) (by omega)
  obtain ⟨cell,role⟩ := imp eq.symm
  dsimp only [core] at same cell role
  have sp : q.serial≤p.serial := by unfold number block at le;rw [eq] at le;omega
  have gap : number f k R p-number f k R q=p.serial-q.serial := by
    unfold number block;rw [eq];omega
  rw [gap]
  simp only [home,base,cornerAt,Rated.Mixed.stamp,labelAt,same,cell,role]
  split
  · have u := fine_norm sp k b s p.cell.2
    simp only [dist,norm] at u ⊢;omega
  have u := fine_norm sp k b s p.cell.1
  simp only [dist,norm] at u ⊢;omega

theorem home_cost (a : Mesh k b R s) (size : b≤2*R*s) (u : q.valid k R G) (v : p.valid k R G)
    (le : number f k R q≤number f k R p) :
    dist (home f pins k b s q) (home f pins k b s p) ≤ 6*s*(number f k R p-number f k R q) := by
  rcases Nat.eq_or_lt_of_le (number_le f v le) with eq|lt
  · exact fine f pins u v eq le
  have d := coarse a (stamp_lt k q.cell (label_ok f pins u)) (stamp_lt k p.cell (label_ok f pins v))
    (core_ok f u) (core_ok f v) lt
  exact Nat.le_trans d (lift_price size lt u.2.2.1)

#print axioms home_cost
end Ticket.Fold

