-- SPDX-License-Identifier: MIT
-- 按层缝高度对任意桥点分类。缝线处向下一层归属，排除拼接歧义。
import RibbonTrace
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

def owner (c : Nat) : Leg → Port
  | .idle j => .frame j
  | .enterA => gate c true
  | .enterB => gate c false
  | .leaveA => .box 0 true
  | .leaveB => .box 0 false

theorem owner_output (c j : Nat) : owner c (Leg.output c j)=lift c (.frame j) := by
  by_cases a : j=c
  · subst j; simp [Leg.output,lift,owner]
  by_cases b : j=c+1
  · subst j; simp [Leg.output,lift,owner,show c+1≠c by omega]
  simp [Leg.output,lift,owner,a,b]
theorem owner_in (c : Nat) (b : Bool) : owner c (inLeg b)=gate c b := by cases b <;> rfl

theorem early (g : Schedule m (c::cs)) (hs : s.Valid m (c::cs).length)
    (hp : (localPath k i (c::cs) s).Has p) (lt : p.2<layerY (i+1)) :
    ∃ d : Leg, d.enabled c ∧ owner c d=s ∧ (Leg.piece i c k d).Has p := by
  rcases split_port c s with ⟨b,rfl⟩|⟨u,rfl⟩
  · rw [local_gate] at hp; exact ⟨_,in_enabled _ _,owner_in _ _,hp⟩
  have r := routed g.tail ((lift_valid g.head _ _).mp hs) (i+1) k
  cases u with
  | box h b =>
    rw [local_box] at hp
    have := (r.bounds _ hp).ymin; omega
  | frame j =>
    rw [local_frame,join_has (meets c r)] at hp
    rcases hp with hp|hp
    · exact ⟨_,Leg.output_enabled _ _,owner_output _ _,hp⟩
    have := (r.bounds _ hp).ymin; omega

theorem late (g : Schedule m (c::cs)) (hs : s.Valid m (c::cs).length)
    (hp : (localPath k i (c::cs) s).Has p) (ge : layerY (i+1)≤p.2) :
    ∃ u : Port, u.Valid m cs.length ∧ s=lift c u ∧ (localPath k (i+1) cs u).Has p := by
  rcases split_port c s with ⟨b,rfl⟩|⟨u,rfl⟩
  · rw [local_gate] at hp
    have := Leg.active_bottom b hp
    omega
  have hu := (lift_valid g.head _ _).mp hs
  have r := routed g.tail hu (i+1) k
  refine ⟨u,hu,rfl,?_⟩
  cases u with
  | box h b => rw [local_box] at hp; exact hp
  | frame j =>
    rw [local_frame,join_has (meets c r)] at hp
    rcases hp with hp|hp
    · have d := (Leg.vertical hp).2
      rw [Leg.lower hp (by omega),← Leg.finish,meets c r]
      exact has_start _
    exact hp

theorem local_disjoint (g : Schedule m cs) (hs : s.Valid m cs.length)
    (ht : t.Valid m cs.length) (hp : (localPath k i cs s).Has p)
    (hq : (localPath l i cs t).Has p) : s=t ∧ k=l := by
  induction cs generalizing i s t with
  | nil =>
    cases s with
    | box _ _ => simp [Port.Valid,Nat.not_lt_zero] at hs
    | frame j =>
      cases t with
      | box _ _ => simp [Port.Valid,Nat.not_lt_zero] at ht
      | frame u =>
        have le : layerY i≤yBottom i := by unfold layerY yBottom; omega
        have x := (down_has le).mp hp
        have y := (down_has le).mp hq
        have e : seam i j k=seam i u l := Prod.ext (x.1.symm.trans y.1) rfl
        exact ⟨congrArg Port.frame (seam_inj e).1,(seam_inj e).2⟩
  | cons c cs ih =>
    by_cases lt : p.2<layerY (i+1)
    · obtain ⟨d,hd,od,u⟩ := early g hs hp lt
      obtain ⟨e,he,oe,v⟩ := early g ht hq lt
      obtain ⟨rfl,eq⟩ := Leg.disjoint hd he u v
      exact ⟨od.symm.trans oe,eq⟩
    obtain ⟨x,hx,rfl,u⟩ := late g hs hp (by omega)
    obtain ⟨y,hy,rfl,v⟩ := late g ht hq (by omega)
    obtain ⟨e,a⟩ := ih g.tail hx hy u v
    exact ⟨congrArg (lift c) e,a⟩

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.local_disjoint
