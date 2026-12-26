-- 从两棵层次键树、保护标签数量及位置误差直接得到真实滑步。无需给定任何排程。
import sparse.TicketSlots
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
open SharedLine (total total_change total_mono)
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
    {T U : Tree (n*n) a} {A : Board}

def restart (n k R b J : Nat) := 2*n+3*b*cap k (bursts R J)
def routing (n k b R s W J h H : Nat) :=
  Trip.frameFee k b R s n (quota k R J W) (phases R) (quantity R J W) h H J W
    (restart n k R b J)

structure Program (n k b R s W J : Nat) : Prop where
  setup : Setup k R J W
  numbers : Trip.Numbers n k b R s (quantity R J W)

theorem Program.fit (z : Program n k b R s W J) : live k W (bursts R J)≤n*n := by
  rw [←lengths]
  exact Nat.le_trans (Nat.le_add_right _ _) z.numbers.spare

theorem cert (z : Program n k b R s W J) (prices : Sizes b h H J c k)
    (linked : Linked T U) (left : Capacity T) (right : Capacity U)
    (root : Rooted T U k W (bursts R J)) (covers : Coverage T U k W (bursts R J) c)
    (site : Location (root.stops z.setup.full z.fit) A (quota k R J W))
    (home1 : site.fromHome=front k W J b s (period z.setup.width))
    (home2 : site.toHome=backSide k W J b s (period z.setup.width))
    (bound : site.fee≤x) : SampleFlux.Certified n A (x+routing n k b R s W J h H) := by
  let seq := period z.setup.width
  have groups : bursts R J=phases R*J := rfl
  have len : quota k R J W=live k W (bursts R J) := lengths _ _ _ _
  obtain ⟨a,b',pairs⟩ := pair linked left right
  obtain ⟨m,jumps⟩ := planned z.setup.full z.fit root pairs len z.numbers.mesh seq z.setup.stages groups n
  let v := orderView len m pairs
  let trip := v.trip seq z.setup.stages groups
  have issued := orders len pairs linked covers seq z.setup.stages groups m
  obtain ⟨ok,clear,paid⟩ := m.shipments site pairs
  refine Trip.post_cert z.numbers trip (View.assignment z.setup v)
    (fun _ hi => View.aligned z.setup v hi b s) prices issued ok clear ?_ jumps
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

theorem execute (z : Program n k b R s W J) (prices : Sizes b h H J c k)
    (linked : Linked T U) (left : Capacity T) (right : Capacity U)
    (root : Rooted T U k W (bursts R J)) (covers : Coverage T U k W (bursts R J) c)
    (site : Location (root.stops z.setup.full z.fit) A (quota k R J W))
    (home1 : site.fromHome=front k W J b s (period z.setup.width))
    (home2 : site.toHome=backSide k W J b s (period z.setup.width))
    (bound : site.fee≤x) {p : Cell} (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+9000000*(x+routing n k b R s W J h H)) := by
  rw [←SampleFlux.legal_md sol]
  exact (cert z prices linked left right root covers site home1 home2 bound).solve sol

#print axioms cert
#print axioms execute
end Ticket
