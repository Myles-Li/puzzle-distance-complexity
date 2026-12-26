-- 保护标签在原盘上的两类直接计数。两端叶键命中后一定产生所指定的有向跨箱件。
import sparse.TicketCapacity
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
open SharedLine (total)
variable {k W G i j t x y r l M h K b s R N J P n c : Nat}
    {T U : Tree M h} {a b' : Perm M}

def LeftHit (r i j : Nat) (p q : Stub) :=
  p.cell=(r,j) ∧ q.cell.2=i
def RightHit (r i j : Nat) (p q : Stub) :=
  q.cell=(j,r) ∧ p.cell.1=i

def Tags (T U : Tree M h) (k W G z t c : Nat) (hit : Stub → Stub → Prop) :=
  ∃ tag : Nat → Nat, c≤total M tag ∧
    (∀ x, x<M → 0<tag x → T.pin x=true) ∧
    ∀ x, x<M → 0<tag x → ∀ u v, u<M → v<M →
      T.label h x=T.seat h u → U.label h x=U.seat h v →
      tag x≤1 ∧ stamp k W G u=z ∧
        (decode k W u).owner=t ∧ hit (decode k W u) (decode k W v)

structure Coverage (T U : Tree M h) (k W G c : Nat) : Prop where
  row : ∀ z r t i j, z<G → r<k → t<2 → i<k → j<k → i≠j →
    Tags T U k W G z t c (LeftHit r i j)
  col : ∀ z r t i j, z<G → r<k → t<2 → i<k → j<k → i≠j →
    Tags T U k W G z t c (RightHit r i j)

theorem where_is (g : Full k W G) (iM : i<M) (zG : x<G)
    (e : stamp k W G i=x) :
    x*batch k W≤i ∧ i<x*batch k W+batch k W ∧ i<M := by
  have live := g.stamp_lt.mp (show stamp k W G i<G by rw [e];exact zG)
  rw [stamp,if_pos live] at e
  change i/batch k W=x at e
  have h := (Nat.le_div_iff_mul_le g.batchPos).mp (Nat.le_of_eq e.symm)
  have v := (Nat.div_lt_iff_lt_mul g.batchPos).mp (show i/batch k W<x+1 by omega)
  rw [Nat.succ_mul] at v
  exact ⟨h,v,iM⟩

variable {g : Full k W G} {root : Rooted T U k W G} {fit : live k W G≤M}
    {m : Manifest (root.stops g fit) a b'}

theorem hits (paired : Paired T U a b') (linked : Linked T U) (xG : x<G)
    {hit : Stub → Stub → Prop} (tags : Tags T U k W G x t c hit)
    {E : Nat → Leg} (toLeg : ∀ u, u<M → (decode k W (m.starts u)).owner=t →
      hit (decode k W (m.starts u)) (decode k W (m.ends u)) →
      (E u).index=r ∧ (E u).role=t ∧ (E u).first=i ∧ (E u).last=j) :
    c≤span (x*batch k W) (batch k W) (loading E r t i j) := by
  have y := Nat.mul_le_mul_right (batch k W) xG
  rw [Nat.succ_mul] at y
  have lim : x*batch k W+batch k W≤M := Nat.le_trans y fit
  obtain ⟨tag,low,pin,ok⟩ := tags
  refine Nat.le_trans low (forward_lower m paired linked (identity M) lim tag _ pin ?_)
  intro z hz h l r
  obtain ⟨bound,place,role,edge⟩ := ok _ (m.cargo.valid _ hz) h _ _
    (m.starts.valid _ hz) (m.ends.valid _ hz) l r
  have site : stamp k W G z=x := ((m.routed _ hz).1).symm.trans place
  have pos := where_is g hz xG site
  refine ⟨pos.1,pos.2.1,?_⟩
  rw [loading,if_pos (toLeg z hz role edge)]
  exact bound

theorem orders (len : N=live k W G) (paired : Paired T U a b') (linked : Linked T U)
    (coverage : Coverage T U k W G c) (seq : Nat → Season R) (nj : 0<J) (groups : G=P*J)
    (m : Manifest (root.stops g fit) a b') :
    Orders ((orderView len m paired).trip seq nj groups) J (batch k W) c W := by
  let v := orderView len m paired
  have ticks (x i : Nat) (lo : x*(J*batch k W)≤i) (hi : i<(x+1)*(J*batch k W)) :
      View.clock k W J i=x := by
    rw [←Nat.mul_assoc] at lo hi
    have l := (Nat.le_div_iff_mul_le g.batchPos).mpr lo
    have h := (Nat.div_lt_iff_lt_mul g.batchPos).mpr hi
    exact Nat.div_eq_of_lt_le l h
  have high (x) (xp : x<P) (z) (zj : z<J) : block J x z<G := groups ▸ bgrow xp zj
  have which (x z : Nat) :
      x*(J*batch k W)+z*batch k W=block J x z*batch k W := by
    rw [block,Nat.add_mul,Nat.mul_assoc]
  refine ⟨by rw [len,live,groups,Nat.mul_assoc],fun _ _ _ lo hi => ticks _ _ lo hi,?_,?_⟩
  · intro x xp
    constructor
    · intro z zj r t i j rk t2 ik jk diff
      rw [which]
      have e := high x xp z zj
      apply hits (m:=m) paired linked e (coverage.row _ _ _ _ _ e rk t2 ik jk diff)
      intro u _ role hit
      have row : (decode k W (m.starts u)).cell.1=r := congrArg Prod.fst hit.1
      have col : (decode k W (m.starts u)).cell.2=j := congrArg Prod.snd hit.1
      exact ⟨row,role,hit.2,col⟩
    intro z zj r t j _ _ _
    rw [which]
    exact v.h_cap seq (high _ xp _ zj) r t j J
  intro x xp
  constructor
  · intro z zj r t i j rk t2 ik jk diff
    rw [which]
    have e := high x xp z zj
    apply hits (m:=m) paired linked e (coverage.col _ _ _ _ _ e rk t2 ik jk diff)
    intro u _ role hit
    have row : (decode k W (m.ends u)).cell.1=j := congrArg Prod.fst hit.1
    have col : (decode k W (m.ends u)).cell.2=r := congrArg Prod.snd hit.1
    exact ⟨col,role,hit.2,row⟩
  intro z zj r t j _ _ _
  rw [which]
  exact v.v_cap seq (high _ xp _ zj) r t j J

#print axioms orders
end Ticket
