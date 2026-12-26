-- 保护标签给出精确的跨箱供给。角色一的箱号先按转置读取。
import sparse.CrossCapacity
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Leg loading)
open RatedLine (span)
variable {f : Cuts G Z}

def LeftHit (t r i j : Nat) (p q : Stub) :=
  p.cell=rot t (r,j) ∧ (rot t q.cell).2=i
def RightHit (t r i j : Nat) (p q : Stub) :=
  q.cell=rot t (j,r) ∧ (rot t p.cell).1=i

def Tags (f : Cuts G Z) (T U : Tree M h) (k R z t c : Nat) (hit : Stub → Stub → Prop) :=
  ∃ tag : Nat → Nat, c≤total M tag ∧
    (∀ x, x<M → 0<tag x → T.pin x=true) ∧
    ∀ x, x<M → 0<tag x → ∀ u v, u<M → v<M →
      T.label h x=T.seat h u → U.label h x=U.seat h v →
      tag x≤1 ∧ date f k R u=z ∧
        (decode k R u).owner=t ∧ hit (decode k R u) (decode k R v)

structure Coverage (f : Cuts G Z) (T U : Tree M h) (k R c : Nat) : Prop where
  row : ∀ z r t i j, z<Z → r<k → t<2 → i<k → j<k → i≠j →
    Tags f T U k R z t c (LeftHit t r i j)
  col : ∀ z r t i j, z<Z → r<k → t<2 → i<k → j<k → i≠j →
    Tags f T U k R z t c (RightHit t r i j)

theorem where_is (g : Full k R G) (xG : x<Z) (e : date f k R i=x) :
    f.tick k R x≤i ∧ i<f.tick k R x+f.events k R x := by
  have live := (date_live f i).mp (show date f k R i<Z by rw [e];exact xG)
  rw [date,stamp,if_pos live] at e
  rw [Cuts.step]
  exact (f.burst g xG).mp e

theorem hits {g : Full k R G} {root : Rooted f T U k R} {fit : live k R G≤M}
    {m : Manifest (stops f root g fit) src dst}
    (paired : Paired T U src dst) (linked : Linked T U) (xG : x<Z)
    {hit : Stub → Stub → Prop} (tags : Tags f T U k R x t c hit)
    {E : Nat → Leg} (toLeg : ∀ u, u<M → (decode k R (m.starts u)).owner=t →
      hit (decode k R (m.starts u)) (decode k R (m.ends u)) →
      (E u).index=r ∧ (E u).role=t ∧ (E u).first=i ∧ (E u).last=j) :
    c≤span (f.tick k R x) (f.events k R x) (loading E r t i j) := by
  have lim : f.tick k R x+f.events k R x≤M := by
    rw [Cuts.step];exact Nat.le_trans (f.top _ _ xG) fit
  obtain ⟨tag,low,pin,ok⟩ := tags
  refine Nat.le_trans low (forward_lower m paired linked (identity M) lim tag _ pin ?_)
  intro z hz h l r
  obtain ⟨bound,place,role,edge⟩ := ok _ (m.cargo.valid _ hz) h _ _
    (m.starts.valid _ hz) (m.ends.valid _ hz) l r
  have site : date f k R z=x := ((m.routed _ hz).1).symm.trans place
  have pos := where_is g xG site
  refine ⟨pos.1,pos.2,?_⟩
  rw [loading,if_pos (toLeg z hz role edge)]
  exact bound

theorem Cuts.earlier (f : Cuts G Z) (hi : i<G) (t : Nat) :
    t≤f.part i ↔ f.start t≤i := by
  have z := f.inside hi
  constructor
  · intro h
    exact Nat.le_trans (f.asc _ _ h) z.2.1
  intro h
  by_cases e : f.part i<t
  · have a := f.asc (f.part i+1) t e
    omega
  omega

theorem phase_correct (f : Cuts G (P*J)) (g : Full k R G) (nj : 0<J) (tp : t<P)
    (lo : f.tick k R (t*J)≤i) (hi : i<f.tick k R ((t+1)*J)) :
    Tour.stream f k R J i=t := by
  have h := f.tick_up k R _ _ (Nat.mul_le_mul_right J (show t+1≤P from tp))
  rw [f.tick_last] at h
  have ig := (Nat.div_lt_iff_lt_mul g.batchPos).mpr (Nat.lt_of_lt_of_le hi h)
  have a := (f.earlier ig (t*J)).mpr ((Nat.le_div_iff_mul_le g.batchPos).mpr lo)
  have z := (Nat.div_lt_iff_lt_mul g.batchPos).mpr hi
  have bad := Nat.not_le_of_gt z
  have small := mt (f.earlier ig ((t+1)*J)).mp bad
  exact Nat.div_eq_of_lt_le a (Nat.lt_of_not_ge small)

#print axioms hits
#print axioms phase_correct
end Ticket.Fold

