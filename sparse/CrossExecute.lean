-- 端点树按真实票号给出容量和位置费用后，排程、登记、线路与真步均无需输入。
import sparse.CrossAlign
import sparse.CrossCertified
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open Rated.Mixed
open Rated (thinSize markCost pool_exists)
open RatedLine.Cross (Sizes)
open SharedLine (total total_change total_mono)
variable {k i j t x y r l M h K b s R N J P n c H a Q : Nat}
    {T U : Tree (n*n) a} {A : Board}

def restart (n k R s J : Nat) := 2*n+6*s*priceCap k R (blocks R J)
def routing (n k b R s Q J h H K : Nat) :=
  frameFee k b R s n (quota k R Q) (phases R) (quantity R Q) h H K (restart n k R s J)

structure Program (n k b R s Q J : Nat) : Prop where
  setup : Setup k R J Q
  numbers : Rated.Trip.Numbers n k b R s (quantity R Q)
  ratio : b≤2*R*s

theorem Program.fit (z : Program n k b R s Q J) : live k R (rounds R Q)≤n*n := by
  rw [←lengths]
  exact Nat.le_trans (Nat.le_add_right _ _) z.numbers.spare

abbrev Cut {n k b R s Q J : Nat} (z : Program n k b R s Q J) := partition R Q z.setup.stages

theorem cert (z : Program n k b R s Q J) (prices : Sizes k (thinSize k b) b h H J c)
    (width : (Q/J+1)*R≤K)
    (linked : Linked T U) (left : Capacity T) (right : Capacity U)
    (root : Rooted (Cut z) T U k R) (covers : Coverage (Cut z) T U k R c)
    (site : Location (stops (Cut z) root z.setup.full z.fit) A (quota k R Q))
    (home1 : site.fromHome=front (Cut z) k J b s (pins z.setup.width))
    (home2 : site.toHome=back (Cut z) k J b s (pins z.setup.width))
    (bound : site.fee≤x) : Certified n A (x+routing n k b R s Q J h H K) := by
  let seq := pins z.setup.width
  have groups : blocks R J=phases R*J := rfl
  have len : quota k R Q=live k R (rounds R Q) := lengths _ _ _
  obtain ⟨a,b',pairs⟩ := pair linked left right
  obtain ⟨m,jumps⟩ := planned z.setup.full z.fit root pairs len z.numbers.mesh z.ratio seq
    z.setup.stages groups n
  let v := routed len m pairs
  let trip := v.trip seq z.setup.stages groups
  have issued := orders (P:=phases R) len pairs linked covers seq z.setup.stages
    (fun t _ => Nat.le_trans (Nat.mul_le_mul_right _ (width_bound z.setup.stages R Q t).2) width) m
  obtain ⟨ok,clear,paid⟩ := m.shipments site pairs
  have mesh := z.numbers.mesh
  obtain ⟨pool⟩ := pool_exists mesh.pitch mesh.residues mesh.size z.numbers.cover z.numbers.room
  refine furnish mesh pool z.numbers.fit trip (Tour.assignment z.setup v)
    (fun _ hi => Tour.aligned z.setup v hi b s) z.numbers.pos z.numbers.spare
    issued prices ok clear ?_ jumps
  refine Nat.le_trans ?_ (Nat.le_trans paid bound)
  unfold markCost ExactShift.cost
  apply Nat.add_le_add
  · apply total_mono
    intro i hi
    dsimp only [leftRef,trip]
    rw [v.fromFront _ _ _ hi,home1]
    exact Nat.le_refl _
  apply total_mono
  intro i hi
  dsimp only [rightRef,trip]
  rw [v.toBack _ _ _ hi,home2]
  exact Nat.le_refl _

#print axioms cert
end Ticket.Fold

