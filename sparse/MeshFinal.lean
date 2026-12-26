-- 微箱运输主定理。输入只有名义余类、原盘与端点对应、分组计数和整数尺寸。
import sparse.MeshPost
namespace Rated.Trip
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Packing
open SharedLine (total)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {F : Dest} {f : Nat → Cell} {A : Board}

structure Numbers (n k b R s Q : Nat) : Prop where
  mesh : Mesh k b R s
  fit : k*b<n
  cover : b-4≤(R+1)*s
  room : Q*(R*R)+Reserve R*Reserve R≤(b-4)*(b-4)
  pos : 0<seats k R Q
  spare : seats k R Q+3≤n*n

theorem post_cert (z : Numbers n k b R s Q) (w : Trip k R (seats k R Q) P)
    (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=seatRef k b R s (F j))
    (sizes : Sizes b h H J sup k) (orders : Orders w J a sup cap)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ∀ j, j<seats k R Q → A (f j)≠corner n)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y) :
    SampleFlux.Certified n A (x+frameFee k b R s n (seats k R Q) P Q h H J cap y) := by
  obtain ⟨pool⟩ := pool_exists z.mesh.pitch z.mesh.residues z.mesh.size z.cover z.room
  exact cert z.mesh pool z.fit w u src z.pos z.spare (orders.first z.mesh sizes)
    (orders.second z.mesh sizes) ok clear cost jumps

theorem posted (z : Numbers n k b R s Q) (w : Trip k R (seats k R Q) P)
    (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=seatRef k b R s (F j))
    (sizes : Sizes b h H J sup k) (orders : Orders w J a sup cap)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ∀ j, j<seats k R Q → A (f j)≠corner n)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y)
    {p : Cell} (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n)
      (Freight.md n A p+9000000*(x+frameFee k b R s n (seats k R Q) P Q h H J cap y)) := by
  rw [←SampleFlux.legal_md sol]
  exact (post_cert z w u src sizes orders ok clear cost jumps).solve sol

#print axioms post_cert
#print axioms posted
end Rated.Trip
