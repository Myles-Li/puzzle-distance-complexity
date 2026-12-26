-- 用原盘提议本身的命中量替代保护标签见证，计数与所有排列无关。
import sparse.RegionLedger
namespace Ticket.Offers
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
open SharedLine (total)
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
    {p q : Cell} {pre post : Nat → Nat} {A : Board}

variable (u : Offers k G)

def rowHits (z t r i j x : Nat) :=
  if u.group x=block 2 z t ∧ u.pin x=true ∧ u.first x=(r,j) ∧ (u.last x).2=i then 1 else 0
def colHits (z t r i j x : Nat) :=
  if u.group x=block 2 z t ∧ u.pin x=true ∧ u.last x=(j,r) ∧ (u.first x).1=i then 1 else 0

structure Plenty (u : Offers k G) (M c : Nat) : Prop where
  row : ∀ z r t i j, z<G → r<k → t<2 → i<k → j<k → i≠j →
    c≤total M (u.rowHits z t r i j)
  col : ∀ z r t i j, z<G → r<k → t<2 → i<k → j<k → i≠j →
    c≤total M (u.colHits z t r i j)

variable (z : Full k W G) (f : Pieces k h)

theorem toTags (tg : i<G) (tr : t<2) {hit : Stub → Stub → Prop} {count : Nat → Nat}
    (large : c≤total M count)
    (ok : ∀ x, x<M → 0<count x → u.pin x=true ∧ u.group x=block 2 i t ∧ count x≤1 ∧
      ∀ a b : Stub, u.first x=a.cell → u.last x=b.cell → hit a b) :
    Tags (u.tree z f M false) (u.tree z f M true) k W G i t c hit := by
  refine ⟨count,large,fun _ hx active => (ok _ hx active).1,?_⟩
  intro x hx a l r _ _ p q
  obtain ⟨_,group,low,whereAt⟩ := ok x hx a
  have valid : u.group x<2*G := by rw [group,Nat.mul_comm 2 G];exact bgrow tg tr
  obtain ⟨live,id,atL⟩ := u.hit z f false valid p
  have atR := (u.hit z f true valid q).2.2
  rw [group,grp,if_pos live] at id
  obtain ⟨b1,b2⟩ := unpack tr (z.stub live).2.1 id
  exact ⟨low,by rw [stamp,if_pos live,b1],b2.symm,whereAt _ _ atL atR⟩

theorem covered (q : u.Plenty M c) :
    Coverage (u.tree z f M false) (u.tree z f M true) k W G c := by
  constructor
  · intro v r t i j vg rk t2 ik jk ne
    apply u.toTags z f vg t2 (q.row v r t i j vg rk t2 ik jk ne)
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
  apply u.toTags z f vg t2 (q.col v r t i j vg rk t2 ik jk ne)
  intro x _ active
  unfold colHits at active ⊢
  split at active
  · rename_i a
    refine ⟨a.2.1,a.1,by split <;>omega,?_⟩
    intro p q left right
    rw [RightHit,←left,←right]
    exact a.2.2
  omega

theorem cert (z : Program n k b R s W J) (f : Pieces k h)
    (u : Offers k (bursts R J)) (prices : Sizes b l H J c k)
    (cover : u.Plenty (n*n) c)
    (left : Capacity (u.tree z.setup.full f (n*n) false))
    (right : Capacity (u.tree z.setup.full f (n*n) true))
    (ok : u.Valid n b s J (period z.setup.width) A pre post)
    (cost : u.bill z.setup.full f n b pre post≤x) :
    SampleFlux.Certified n A (x+routing n k b R s W J l H) := by
  have mesh := z.numbers.mesh
  have fit := z.numbers.fit
  have len : quota k R J W=live k W (bursts R J) := lengths _ _ _ _
  let site := u.ledger z.setup.full f _ z.fit ok mesh fit len
  exact Ticket.cert z prices (u.linked _ _ _) left right (u.rooted _ _ _)
    (u.covered _ _ cover) site rfl rfl
    (Nat.le_trans (Nat.le_of_eq (u.amount _ _ _ _ ok mesh fit len)) cost)

#print axioms cert
end Ticket.Offers
