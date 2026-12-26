-- 角色一换轴。保护的标签在配平中留在叶上，因此先验命中数就是构造所需的后验供给下界。
import sparse.CrossStock
import sparse.FoldLedger
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated (thinSize)
open Rated (Mesh cornerAt)

variable {pre post : Nat → Nat} {A : Board}

def rowHits (k D : Nat) (u : Offers (k*D) Z) (z t r i j x : Nat) :=
  if u.group x=block 2 z t ∧ u.pin x=true ∧ face D (u.first x)=Rated.Mixed.rot t (r,j) ∧
    (Rated.Mixed.rot t (face D (u.last x))).2=i then 1 else 0
def colHits (k D : Nat) (u : Offers (k*D) Z) (z t r i j x : Nat) :=
  if u.group x=block 2 z t ∧ u.pin x=true ∧ face D (u.last x)=Rated.Mixed.rot t (j,r) ∧
    (Rated.Mixed.rot t (face D (u.first x))).1=i then 1 else 0

structure Plenty (u : Offers (k*D) Z) (M c : Nat) : Prop where
  row : ∀ z r t i j, z<Z → r<k → t<2 → i<k → j<k → i≠j →
    c≤total M (rowHits k D u z t r i j)
  col : ∀ z r t i j, z<Z → r<k → t<2 → i<k → j<k → i≠j →
    c≤total M (colHits k D u z t r i j)

namespace Atlas
variable (z : Atlas k D R G Z) (u : Offers (k*D) Z) (f : Pieces (k*D) h)
theorem toTags (tg : i<Z) (tr : t<2) {hit : Stub → Stub → Prop} {count : Nat → Nat}
    (large : c≤total M count)
    (ok : ∀ x, x<M → 0<count x → u.pin x=true ∧ u.group x=block 2 i t ∧ count x≤1 ∧
      ∀ a b : Stub, face D (u.first x)=a.cell → face D (u.last x)=b.cell → hit a b) :
    Tags z.f (z.tree u f M false) (z.tree u f M true) k R i t c hit := by
  refine ⟨count,large,fun _ hx active => (ok _ hx active).1,?_⟩
  intro x hx a l r _ _ p q
  obtain ⟨_,same,low,whereAt⟩ := ok x hx a
  have valid : u.group x<2*Z := by rw [same,Nat.mul_comm 2 Z];exact bgrow tg tr
  obtain ⟨live,id,atL⟩ := z.hit u f false valid p
  have atR := (z.hit u f true valid q).2.2
  rw [same,group,if_pos live] at id
  obtain ⟨b1,b2⟩ := unpack tr (z.g.stub live).2.1 id
  refine ⟨low,b1.symm,b2.symm,whereAt _ _ ?_ ?_⟩
  · change face D (u.spot false x)=_
    rw [atL,cubeAt,cube_face z.sq (z.raw _).1]
  change face D (u.spot true x)=_
  rw [atR,cubeAt,cube_face z.sq (z.raw _).1]

theorem covered (q : Plenty u M c) :
    Coverage z.f (z.tree u f M false) (z.tree u f M true) k R c := by
  constructor
  · intro v r t i j vg rk t2 ik jk ne
    apply z.toTags u f vg t2 (q.row v r t i j vg rk t2 ik jk ne)
    intro x _ active
    unfold rowHits at active ⊢
    split at active
    · rename_i a
      refine ⟨a.2.1,a.1,by split <;>omega,?_⟩
      intro p q left right
      rw [LeftHit,←left,←right]
      exact a.2.2
    omega
  intro v r t i j vg rk t2 ik jk ne
  apply z.toTags u f vg t2 (q.col v r t i j vg rk t2 ik jk ne)
  intro x _ active
  unfold colHits at active ⊢
  split at active
  · rename_i a
    refine ⟨a.2.1,a.1,by split <;>omega,?_⟩
    intro p q left right
    rw [RightHit,←left,←right]
    exact a.2.2
  omega
end Atlas

def mapOf (z : Program n k b R s Q J) (sq : D*D=R) : Atlas k D R (rounds R Q) (blocks R J) :=
  ⟨Cut z,z.setup.full,sq⟩

theorem certified (z : Program n k b R s Q J) (sq : D*D=R) (p : Pieces (k*D) a) (align : Aligned p)
    (u : Offers (k*D) (blocks R J)) (prices : RatedLine.Cross.Sizes k (thinSize k b) b h l J c)
    (width : (Q/J+1)*R≤K)
    (cover : Plenty u (n*n) c)
    (left : Capacity ((mapOf z sq).tree u p (n*n) false))
    (right : Capacity ((mapOf z sq).tree u p (n*n) true))
    (ok : Atlas.Valid u n b s J (pins z.setup.width) A pre post)
    (cost : (mapOf z sq).bill u p n s pre post≤x) :
    Rated.Mixed.Certified n A (x+routing n k b R s Q J h l K) := by
  have mesh := z.numbers.mesh
  have fit := z.numbers.fit
  have len : quota k R Q=live k R (rounds R Q) := lengths _ _ _
  let w := mapOf z sq
  let site := w.ledger u p _ z.fit ok mesh z.ratio align fit len
  exact cert z prices width (w.linked _ _ _) left right (w.rooted _ _ _)
    (w.covered _ _ cover) site rfl rfl
    (Nat.le_trans (Nat.le_of_eq (w.amount _ _ _ _ ok mesh z.ratio align fit len)) cost)

#print axioms certified
end Ticket.Fold

