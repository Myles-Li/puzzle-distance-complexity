-- 双端配平并冻结后，所有名义件数和真实小段的时间边界自动成立。
import sparse.CrossCoverage
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed

theorem left_leg {w : Arc} (pin : Pin R) (role : w.role=t)
    (cell : w.src=rot t (r,j)) (other : (rot t w.dst).2=i) (k : Nat) :
    let e := w.initial pin k
    e.index=r ∧ e.role=t ∧ e.first=i ∧ e.last=j := by
  subst t
  simp only [Arc.initial,cell,rot] at other ⊢
  split <;> simp_all only [rot,if_pos,if_neg,if_true,if_false,true_and,and_true]

theorem right_leg {w : Arc} (pin : Pin R) (role : w.role=t)
    (cell : w.dst=rot t (j,r)) (other : (rot t w.src).1=i) (k : Nat) :
    let e := w.final pin k
    e.index=r ∧ e.role=t ∧ e.first=i ∧ e.last=j := by
  subst t
  simp only [Arc.final,cell,rot] at other ⊢
  split <;> simp_all only [rot,if_pos,if_neg,if_true,if_false,true_and,and_true]

theorem orders {f : Cuts G (P*J)} {g : Full k R G} {root : Rooted f T U k R} {fit : live k R G≤M}
    (len : N=live k R G) (paired : Paired T U src dst) (linked : Linked T U)
    (coverage : Coverage f T U k R c) (seq : Nat → Pin R) (nj : 0<J)
    (widths : ∀ t,t<P*J → f.width t*R≤K)
    (m : Manifest (stops f root g fit) src dst) :
    Orders ((routed len m paired).trip seq nj (P:=P) rfl) (f.tick k R) J c K := by
  let v := routed len m paired
  refine ⟨f.tick_up _ _,f.tick_zero _ _,(f.tick_last k R).trans len.symm,
    fun _ ht _ lo hi => phase_correct f g nj ht lo hi,?_,?_⟩
  · intro z h
    constructor
    · intro r t i j rk t2 ik jk diff
      apply hits (m:=m) paired linked h (coverage.row _ _ _ _ _ h rk t2 ik jk diff)
      intro x _ role hit
      exact left_leg (w:=v.arc x) _ role hit.1 hit.2 k
    intro r t j _ _ _
    exact Nat.le_trans (v.h_cap seq h r t j J) (widths _ h)
  intro z h
  constructor
  · intro r t i j rk t2 ik jk diff
    apply hits (m:=m) paired linked h (coverage.col _ _ _ _ _ h rk t2 ik jk diff)
    intro x _ role hit
    exact right_leg (w:=v.arc x) _ role hit.1 hit.2 k
  intro r t j _ _ _
  exact Nat.le_trans (v.v_cap seq h r t j J) (widths _ h)

#print axioms orders
end Ticket.Fold

