-- SPDX-License-Identifier: MIT
-- 固定的目标置换为两圈依次平移。先证无逆向退步，再另证真实空格轨迹能给任一门牌多付两步。
import PayerMap
open ClearRows
namespace Geo.Payer
variable {n k : Nat} (z : Space n k) {x y w : XY}

def net (z : Space n k) := compose (primary z).spin (secondary z).spin

theorem step_md (e : Adj y x) : md x y=1 := by
  unfold Adj at e
  unfold md
  omega

theorem pair_md (a : Adj y x) (b : Adj w y) (diff : x≠w) : md x w=2 := by
  have ne : ¬(x.1=w.1 ∧ x.2=w.2) := fun eq => diff (Prod.ext eq.1 eq.2)
  unfold Adj at a b
  unfold md
  omega

theorem net_exact (v : XY) : (net z v).cost=md v (net z v).pos := by
  unfold net compose
  rcases (primary z).move v with first|⟨ip,op,e,pay⟩
  · rw [first]
    dsimp only
    rcases (secondary z).move v with second|⟨_,_,f,due⟩
    · simp [second,md]
    rw [step_md f,due]
  rcases (secondary z).move ((primary z).spin v).pos with second|⟨iq,oq,f,due⟩
  · rw [second,pay]
    exact (step_md e).symm
  have ne : v≠((secondary z).spin ((primary z).spin v).pos).pos := by
    intro eq
    rw [← eq] at oq
    exact not_both z op iq ip oq e
  rw [pair_md e f ne,pay,due]

theorem net_out (out : ¬area n k x) : net z x=⟨x,0⟩ := by
  have first := (primary z).free (fun hx => out (first_in z (v:=x) hx))
  have second := (secondary z).free (fun hx => out (second_in z (v:=x) hx))
  simp [net,compose,first,second]

theorem net_in (h : area n k x) : area n k (net z x).pos := by
  have after : area n k ((primary z).spin x).pos := by
    rcases (primary z).move x with idle|hit
    · rw [idle]
      exact h
    exact first_in z hit.2.1
  unfold net compose
  dsimp only
  rcases (secondary z).move ((primary z).spin x).pos with idle|hit
  · rw [idle]
    exact after
  exact second_in z hit.2.1

theorem first_move (i : Fin k) :
    (primary z).spin (below n i.val)=⟨cross n i.val,1⟩ := by
  obtain ⟨ha,p,q⟩ := first_port z i
  rw [← p,(primary z).hit ha,q]

theorem second_move (i : Fin k) :
    (secondary z).spin (cross n i.val)=⟨near n i.val,1⟩ := by
  obtain ⟨ha,p,q⟩ := second_port z i
  rw [← p,(secondary z).hit ha,q]

theorem net_moves (i : Fin k) : net z (below n i.val)=⟨near n i.val,2⟩ := by
  simp only [net,compose,first_move z i,second_move z i]

theorem net_fixes (i : Fin k) : net z (entry n i.val)=⟨entry n i.val,0⟩ := by
  simp [net,compose,(primary z).free (skips1 z i),(secondary z).free (skips2 z i)]

theorem fence (n k : Nat) : Boundary (area n k) := by
  intro u v s out hv hs adj
  unfold Adj at adj
  unfold area at out hv hs
  unfold md
  omega

#print axioms net_exact
#print axioms net_moves
#print axioms net_fixes
#print axioms fence
end Geo.Payer
