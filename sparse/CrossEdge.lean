-- 把首末大箱的坐标压平，按实际票给每端逐项计费，适用于任意槽位排列。
import sparse.CrossOrders
import sparse.FilterCount
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Freight
open SharedLine (total total_mono total_const total_change total_reverse total_add total_mul transpose)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {q : Mesh k b R s} {w : Trip k R N P} {F : Dest} {f : Nat → Cell} {A : Board}


def edgeFee (k b i : Nat) := if rim k i then b else 0
def boxFee (k b : Nat) (p : Cell) := edgeFee k b p.1+edgeFee k b p.2
def seatFee (k b i : Nat) := boxFee k b (square k (macroId k i))
def edgeTotal (k b R Q : Nat) := Q*(R*R)*(k*(4*b))
def flatRef (k b R s i : Nat) :=
  base k b s (square k (macroId k i)) (square R (minorId k R i))

theorem edge_sum (k b : Nat) : total k (edgeFee k b) ≤ 2*b := by
  have bound : ∀ i, i<k → edgeFee k b i ≤
      (if i=0 then b else 0)+(if i=k-1 then b else 0) := by
    intro i _
    unfold edgeFee rim
    split <;>split <;>split <;>omega
  have h := total_mono k bound
  rw [total_add] at h
  have p : Sep k (id : Nat → Nat) := fun _ _ _ _ e => e
  rw [Nat.two_mul]
  exact Nat.le_trans h (Nat.add_le_add (pick_one p 0 b) (pick_one p (k-1) b))

theorem box_sum (k b : Nat) :
    total (k*k) (fun j => boxFee k b (square k j)) ≤ k*(4*b) := by
  rw [Ticket.split_index]
  let g := fun i j => edgeFee k b i + edgeFee k b j
  have bound : total k (fun i => total k (g i)) ≤ k*(4*b) := by
    dsimp only [g]
    simp only [total_add,total_const,total_mul]
    have h := Nat.mul_le_mul_left k (edge_sum k b)
    rw [show 4*b=2*b+2*b by omega,Nat.mul_add k]
    exact Nat.add_le_add h h
  refine Nat.le_trans (Nat.le_of_eq ?_) bound
  apply total_change
  intro i _
  apply total_change
  intro j hj
  simp only [boxFee,square,bdiv hj,bmod hj,g]

theorem seat_fee_total (u : Assignment (seats k R Q) F) (b : Nat) :
    total (seats k R Q) (fun i => seatFee k b (F i)) ≤ edgeTotal k b R Q := by
  refine Nat.le_trans (inc_total u.2 (g:=id) (fun i hi => ⟨_,u.1 _ hi,rfl⟩) (seatFee k b)) ?_
  unfold seats edgeTotal
  rw [Ticket.split_index,←total_const (Q*(R*R)) (k*(4*b))]
  apply total_mono
  intro i _
  refine Nat.le_trans (Nat.le_of_eq ?_) (box_sum k b)
  apply total_change
  intro j hj
  simp only [id,seatFee,macroId,bmod hj]

theorem squash_norm (q : Mesh k b R s) (h : x<R) (i : Nat) :
    norm (block b i (squash k i x*s)) (block b i (x*s))≤edgeFee k b i := by
  have := q.small h
  unfold squash edgeFee
  split <;> simp only [Nat.zero_mul,norm,block,Nat.add_zero,Nat.add_sub_cancel_left,
    Nat.sub_eq_zero_of_le (Nat.le_add_right (i*b) (x*s))] <;>omega

theorem flatten_cost (q : Mesh k b R s) (p z : Cell) (a : inside R z) :
    dist (base k b s p z) (cornerAt b s p z) ≤ boxFee k b p := by
  have left := squash_norm q a.1 p.1
  have right := squash_norm q a.2 p.2
  simp only [base,stamp,cornerAt,dist,boxFee,norm] at left right ⊢
  omega

theorem flat_cost (q : Mesh k b R s) (i : Nat) :
    dist (flatRef k b R s i) (seatRef k b R s i) ≤ seatFee k b i :=
  flatten_cost q _ _ (square_inside (Nat.mod_lt _ (Nat.mul_pos q.residues q.residues)))

theorem flat_chair (u : Pool (b-4) R s Q) (q : Mesh k b R s) (p : Plane k b)
    (hi : i<seats k R Q) :
    dist (flatRef k b R s i) (chairMap u p i) ≤ 2*s+8+(seatFee k b i + spill k b R s Q i) := by
  exact Nat.le_trans (tri _ _ _) (Nat.le_trans
    (Nat.add_le_add (flat_cost q i) (u.deviation q p hi)) (by omega))

#print axioms seat_fee_total
#print axioms flat_chair
end Rated.Mixed

