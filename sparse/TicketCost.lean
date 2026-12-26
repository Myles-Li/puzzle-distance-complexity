-- 重启距离由顶点秩差支付。横向换行和跨小段都留有足够的回绕空间。
import sparse.TicketRank
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated
variable {k W G i j t x y r l M h K b s R : Nat}
    {q p : Stub} {B : Nat → Nat → Cell} {m : Mesh k b R s}

theorem across_rows (u : q.valid k W G) (_v : p.valid k W G)
    (eq : q.burst=p.burst) (lt : q.cell.1<p.cell.1) :
    q.rank k+2*k≤p.rank k := by
  have mul := Nat.mul_le_mul_right (jumpRow k) lt
  rw [Nat.succ_mul] at mul
  have x := u.2.2.2.2
  have y := u.2.1
  unfold Stub.rank Stub.localRank block
  rw [eq]
  unfold jumpRow at mul ⊢
  omega

theorem close_ranks (pk : 0<k) (u : q.valid k W G) (v : p.valid k W G)
    (le : q.rank k≤p.rank k) (near : p.rank k-q.rank k<2*k) :
    q.burst=p.burst ∧ q.cell.1=p.cell.1 ∧ q.cell.2≤p.cell.2 ∧
      p.cell.2-q.cell.2≤p.rank k-q.rank k ∧
      (p.rank k=q.rank k → q.cell=p.cell ∧ q.owner=p.owner) := by
  have same : q.burst=p.burst := by
    have := gap_pos pk
    rcases Nat.lt_trichotomy q.burst p.burst with low|hit|high
    · have := Stub.top u v low;omega
    · exact hit
    have := Stub.top v u high;omega
  have row : q.cell.1=p.cell.1 := by
    rcases Nat.lt_trichotomy q.cell.1 p.cell.1 with low|hit|high
    · have := across_rows u v same low;omega
    · exact hit
    have := across_rows v u same.symm high;omega
  refine ⟨same,row,?_⟩
  have x := u.2.1
  have y := v.2.1
  simp only [Stub.rank,Stub.localRank,block,same,row] at le ⊢
  exact ⟨by omega,by omega,fun _ => ⟨Prod.ext row (by omega),by omega⟩⟩

def terminal (b s : Nat) (B : Nat → Nat → Cell) (q : Stub) :=
  cornerAt b s q.cell (B q.burst q.owner)

theorem gap_cost (a : Mesh k b R s) (c : ∀ t r, inside R (B t r))
    (u : q.valid k W G) (v : p.valid k W G)
    (le : q.rank k≤p.rank k) :
    dist (terminal b s B q) (terminal b s B p)≤3*b*(p.rank k-q.rank k) := by
  by_cases far : 2*k≤p.rank k-q.rank k
  · have y := dist_cap (a.ref u.2.2.2 (c q.burst q.owner)) (a.ref v.2.2.2 (c p.burst p.owner))
    refine Nat.le_trans y ?_
    have w := Nat.mul_le_mul_left b far
    rw [Nat.mul_left_comm b 2,Nat.mul_comm b k] at w
    rw [Nat.mul_assoc]
    omega
  obtain ⟨same,row,col,amount,eq⟩ := close_ranks a.rows u v le (by omega)
  by_cases zero : p.rank k=q.rank k
  · obtain ⟨site,sign⟩ := eq zero
    simp [terminal,site,same,sign,dist,zero]
  have u1 := a.small (c q.burst q.owner).1
  have v1 := a.small (c p.burst p.owner).1
  have u2 := a.small (c q.burst q.owner).2
  have v2 := a.small (c p.burst p.owner).2
  have x : q.cell.2*b≤p.cell.2*b := Nat.mul_le_mul_right b col
  have y : p.cell.2*b≤(p.rank k-q.rank k)*b+q.cell.2*b := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right b (by omega)
  have price := Nat.mul_le_mul_right b (show 1≤p.rank k-q.rank k by omega)
  rw [Nat.one_mul] at price
  rw [Nat.mul_assoc,Nat.mul_comm b]
  simp only [terminal,cornerAt,block,dist,row]
  have a1 := Nat.zero_le ((B q.burst q.owner).1*s)
  have a2 := Nat.zero_le ((B p.burst p.owner).1*s)
  have a3 := Nat.zero_le ((B q.burst q.owner).2*s)
  have a4 := Nat.zero_le ((B p.burst p.owner).2*s)
  omega

def transfer (k W G b s : Nat) (B : Nat → Nat → Cell) (i j : Nat) :=
  if i<live k W G ∧ j<live k W G then
    dist (terminal b s B (decode k W i)) (terminal b s B (odd (decode k W j))) else 0

theorem transfer_limit (a : Mesh k b R s) (c : ∀ t r, inside R (B t r)) (g : Full k W G)
    (le : rank k W G i≤recv k W G j) :
    transfer k W G b s B i j ≤ 3*b*(recv k W G j-rank k W G i) := by
  unfold transfer
  split
  · rename_i h
    obtain ⟨jm,hit⟩ := mate_at g h.2
    simp only [recv,rank,if_pos h.1,if_pos jm,hit] at le ⊢
    exact gap_cost a c (g.stub h.1) (odd_ok (g.stub h.2)) le
  exact Nat.zero_le _

#print axioms transfer_limit
end Ticket
