-- SPDX-License-Identifier: MIT
-- 加上上侧 100 格直段后的外桥。末层自带下侧 100 格直段，包括没有交换的情况。
import RibbonTouch
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

def margin (j : Nat) (k : Fin 4) := down (centerX j+offset k) yTop (layerY 0)
theorem margin_ok (j : Nat) (k : Fin 4) :
    Trace (margin j k) (topPort j k) (seam 0 j k)
      (fun p => p.1=centerX j+offset k ∧ yTop≤p.2 ∧ p.2≤layerY 0) :=
  Trace.downTrace _ (by decide)

theorem wire_frame (cs : List Nat) (k : Fin 4) (j : Nat) :
    wire cs k (.frame j)=(margin j k).join (localPath k 0 cs (.frame j)) := by
  rw [wire,localPath]; rfl

theorem margin_eq (g : Schedule m cs) (hj : j<m) (k : Fin 4) :
    (margin j k).finish=(localPath k 0 cs (.frame j)).start := by
  have r := routed g (s:=.frame j) hj 0 k
  rw [r.start,(margin_ok j k).finish]; rfl

theorem wire_simple (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (wire cs k s).Simple := by
  have r := routed g hs 0 k
  cases s with
  | box h b => exact r.simple
  | frame j =>
    have z := margin_ok j k
    rw [wire_frame]
    apply z.simple.join r.simple (margin_eq g hs k)
    intro p a b
    obtain ⟨ex,_,ey⟩ := (z.has _).mp a
    have lo := (r.bounds _ b).ymin
    rw [z.finish]
    exact Prod.ext ex (by simp [seam]; omega)

theorem wire_start (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (wire cs k s).start=source cs k s := by
  cases s with
  | box h b => exact (routed g hs 0 k).start
  | frame j => exact (join_start (margin j k) _).trans (margin_ok j k).start

theorem wire_finish (g : Schedule m cs) (hs : s.Valid m cs.length) (k : Fin 4) :
    (wire cs k s).finish=sink cs k (target cs s) := by
  have r := routed g hs 0 k
  cases s with
  | box h b => exact r.finish
  | frame j => rw [wire_frame]; exact (join_finish (margin_eq g hs k)).trans r.finish

theorem wire_split (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (wire cs k s).Has p) :
    (∃ j, s=.frame j ∧ p.1=centerX j+offset k ∧ yTop≤p.2 ∧ p.2<layerY 0) ∨
    (localPath k 0 cs s).Has p := by
  cases s with
  | box h b => exact Or.inr hp
  | frame j =>
    have eq := margin_eq (j:=j) g hs k
    rw [wire_frame] at hp
    rcases (join_has eq).mp hp with a|b
    · obtain ⟨x,y,z⟩ := ((margin_ok j k).has _).mp a
      by_cases e : p.2=layerY 0
      · right
        have f : p=(margin j k).finish := by rw [(margin_ok _ _).finish]; exact Prod.ext x e
        rw [f,eq]; exact has_start _
      exact Or.inl ⟨j,rfl,x,y,by omega⟩
    exact Or.inr b

theorem wire_disjoint (g : Schedule m cs) (hs : s.Valid m cs.length)
    (ht : t.Valid m cs.length) (hp : (wire cs k s).Has p)
    (hq : (wire cs l t).Has p) : s=t ∧ k=l := by
  rcases wire_split g hs hp with ⟨j,rfl,x,_,lt⟩|u <;>
    rcases wire_split g ht hq with ⟨j',rfl,x',_,lt'⟩|v
  · have e : seam 0 j k=seam 0 j' l := Prod.ext (x.symm.trans x') rfl
    exact ⟨congrArg Port.frame (seam_inj e).1,(seam_inj e).2⟩
  · have := ((routed g ht 0 l).bounds _ v).ymin; omega
  · have := ((routed g hs 0 k).bounds _ u).ymin; omega
  exact local_disjoint g hs ht u v

theorem sink_box_earlier (k : Fin 4) (b : Bool) (hh : h<cs.length) :
    (sink cs k (.box h b)).2<yBottom cs.length := by
  have := offset_bound k
  cases b <;> simp [sink,targetAt,north,eastPort,center,yBottom,layerY,H] <;> omega

structure Body (m : Nat) (cs : List Nat) (k : Fin 4) (s : Port) (p : Cell) : Prop where
  xmin : 182≤p.1
  xmax : p.1≤118+100*(m:Int)
  ymin : yTop≤p.2
  ymax : p.2≤yBottom cs.length
  top : p.2=yTop → ∃ j, s=.frame j ∧ p=topPort j k
  bottom : p.2=yBottom cs.length → ∃ j, target cs s=.frame j ∧ p=bottomPort cs.length j k

theorem wire_body (g : Schedule m cs) (hs : s.Valid m cs.length) (hp : (wire cs k s).Has p) :
    Body m cs k s p := by
  have a : yTop<layerY 0 := by decide
  have b : layerY 0<yBottom cs.length := by unfold layerY yBottom H;omega
  rcases wire_split g hs hp with ⟨j,rfl,x,y,z⟩|q
  · change j<m at hs
    have f := offset_bound k
    refine ⟨?_,?_,y,by omega,fun e => ⟨j,rfl,Prod.ext x e⟩,by intro; omega⟩
    all_goals unfold centerX at x; omega
  have r := routed g hs 0 k
  obtain ⟨xmin,xmax,ymin,ymax⟩ := r.bounds p q
  rw [Nat.zero_add] at ymax
  refine ⟨xmin,xmax,by omega,ymax,by intro; omega,?_⟩
  intro e
  have eq : p=sink cs k (target cs s) := r.bottom _ q (by rw [Nat.zero_add,e])
  have v := target_valid g hs
  cases t : target cs s with
  | frame j =>
    rw [t] at eq
    exact ⟨j,rfl,by simpa [sink,targetAt] using eq⟩
  | box h b =>
    rw [t] at v eq
    have lt := sink_box_earlier (cs:=cs) (h:=h) k b v
    rw [← eq,e] at lt
    omega

theorem wire_core (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (wire cs k s).Has p) (hh : h<cs.length) (box : core h (col cs h) p) :
    (∃ b, s=.box h b ∧ p=source cs k s) ∨
    (∃ b, target cs s=.box h b ∧ p=sink cs k (target cs s)) := by
  rcases wire_split g hs hp with ⟨_,_,_,_,lt⟩|q
  · simp only [core,center,layerY,H] at box lt; omega
  have t := local_core g hs q hh (by rw [Nat.zero_add]; exact box)
  rcases t with ⟨b,rfl,e⟩|z
  · exact Or.inl ⟨b,rfl,e⟩
  exact Or.inr z

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.wire_simple
#print axioms RibbonLayout.Bridge.wire_disjoint
#print axioms RibbonLayout.Bridge.wire_core
#print axioms RibbonLayout.Bridge.wire_body
