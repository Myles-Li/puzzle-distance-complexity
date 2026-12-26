-- SPDX-License-Identifier: MIT
-- 逐层拼接外桥。上缝处只能命中 frame 入口，下沿只有 frame 终点。
import RibbonPortMap
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

structure Boxed (m i n : Nat) (p : Cell) : Prop where
  xmin : 182≤p.1
  xmax : p.1≤118+100*(m:Int)
  ymin : layerY i≤p.2
  ymax : p.2≤yBottom (i+n)

structure Routed (m i : Nat) (cs : List Nat) (k : Fin 4) (s : Port) : Prop where
  simple : (localPath k i cs s).Simple
  start : (localPath k i cs s).start=sourceAt i cs k s
  finish : (localPath k i cs s).finish=targetAt i cs k (target cs s)
  bounds : ∀ p, (localPath k i cs s).Has p → Boxed m i cs.length p
  top : ∀ p, (localPath k i cs s).Has p → p.2=layerY i → p=sourceAt i cs k s
  bottom : ∀ p, (localPath k i cs s).Has p → p.2=yBottom (i+cs.length) →
      p=targetAt i cs k (target cs s)

theorem y_earlier (i : Nat) : layerY i<layerY (i+1) := by unfold layerY H; omega
theorem y_smaller (i n : Nat) : layerY (i+1)<yBottom (i+(n+1)) := by
  unfold layerY yBottom H; omega
theorem y_step (i c : Nat) (cs : List Nat) :
    i+(c::cs).length=i+1+cs.length := by simp; omega

theorem Boxed.back (q : Boxed m (i+1) cs.length p) (c : Nat) : Boxed m i (c::cs).length p := by
  refine ⟨q.xmin,q.xmax,Int.le_trans (Int.le_of_lt (y_earlier _)) q.ymin,?_⟩
  rw [y_step]; exact q.ymax

theorem first_box {r : Leg} (q : (Leg.piece i c k r).Has p)
    (g : Schedule m (c::cs)) (f : r.fits m) : Boxed m i (c::cs).length p := by
  obtain ⟨a,b,u,v⟩ := Leg.bounds q g.head f
  exact ⟨a,b,u,Int.le_trans v (Int.le_of_lt (y_smaller i cs.length))⟩

theorem output_fits (c : Nat) (h : j<m) : (Leg.output c j).fits m := by
  unfold Leg.output; split
  · exact True.intro
  split
  · exact True.intro
  exact h

theorem end_run (i : Nat) (k : Fin 4) (hj : j<m) : Routed m i [] k (.frame j) := by
  have h : layerY i<yBottom i := by unfold layerY yBottom; omega
  have d := Trace.downTrace (centerX j+offset k) h
  refine ⟨d.simple,d.start,d.finish,?_,?_,?_⟩
  · intro p h0
    obtain ⟨e,a,b⟩ := (d.has _).mp h0
    have f := offset_bound k
    unfold centerX at e
    exact ⟨by omega,by omega,a,b⟩
  · intro p h0 y
    exact Prod.ext ((d.has _).mp h0).1 y
  intro p h0 y
  exact Prod.ext ((d.has _).mp h0).1 y

theorem new_gate (g : Schedule m (c::cs)) (i : Nat) (k : Fin 4) (b : Bool) :
    Routed m i (c::cs) k (gate c b) := by
  have f : (inLeg b).fits m := by cases b <;> exact True.intro
  constructor
  · rw [local_gate]; exact Leg.simple _ _ _ _
  · rw [local_gate,Leg.start,sourceAt_gate]
  · rw [local_gate,Leg.finish,target_gate,targetAt_gate]
  · intro p hp; rw [local_gate] at hp; exact first_box hp g f
  · intro p hp y
    rw [local_gate] at hp
    rw [sourceAt_gate]; exact Leg.upper hp y
  intro p hp y
  rw [local_gate] at hp
  have a := (Leg.vertical hp).2
  have b0 := y_smaller i cs.length
  change p.2=yBottom (i+(cs.length+1)) at y
  omega

theorem meets (c : Nat) (r : Routed m (i+1) cs k (.frame j)) :
    (Leg.piece i c k (Leg.output c j)).finish =
      (localPath k (i+1) cs (.frame j)).start := by
  rw [Leg.finish,Leg.dst_output,r.start]
  rfl

theorem extend_frame (g : Schedule m (c::cs)) (hj : j<m)
    (r : Routed m (i+1) cs k (.frame j)) :
    Routed m i (c::cs) k (lift c (.frame j)) := by
  have e := meets c r
  have q := Leg.simple i c k (Leg.output c j)
  constructor
  · rw [local_frame]
    apply q.join r.simple e
    intro z hz gz
    have a := (Leg.vertical hz).2
    have b := (r.bounds _ gz).ymin
    rw [Leg.finish]
    exact Leg.lower hz (by omega)
  · rw [local_frame,join_start,Leg.start,sourceAt_frame]
  · rw [local_frame,join_finish e,r.finish,target_lift,targetAt_up]
  · intro z hz
    rw [local_frame,join_has e] at hz
    exact hz.elim (fun h => first_box h g (output_fits _ hj)) (fun h => (r.bounds z h).back c)
  · intro z hz y
    rw [local_frame,join_has e] at hz
    rcases hz with hz|hz
    · rw [sourceAt_frame]; exact Leg.upper hz y
    have a := (r.bounds _ hz).ymin
    have b := y_earlier i
    omega
  intro z hz y
  rw [local_frame,join_has e] at hz
  rcases hz with hz|hz
  · have a := (Leg.vertical hz).2
    have b := y_smaller i cs.length
    change z.2=yBottom (i+(cs.length+1)) at y
    omega
  rw [y_step] at y
  rw [target_lift,targetAt_up]
  exact r.bottom _ hz y

theorem extend_box (c : Nat) (r : Routed m (i+1) cs k (.box h b)) :
    Routed m i (c::cs) k (lift c (.box h b)) := by
  constructor
  · rw [local_box]; exact r.simple
  · rw [local_box,r.start,sourceAt_box]
  · rw [local_box,r.finish,target_lift,targetAt_up]
  · intro z hz; rw [local_box] at hz; exact (r.bounds z hz).back c
  · intro z hz y
    rw [local_box] at hz
    have a := (r.bounds _ hz).ymin
    have d := y_earlier i
    omega
  intro z hz y
  rw [local_box] at hz
  rw [y_step] at y
  rw [target_lift,targetAt_up]
  exact r.bottom _ hz y

theorem routed (g : Schedule m cs) (hs : s.Valid m cs.length) (i : Nat) (k : Fin 4) :
    Routed m i cs k s := by
  induction cs generalizing i s with
  | nil =>
    cases s with
    | frame j => exact end_run i k hs
    | box h b => simp [Port.Valid,Nat.not_lt_zero] at hs
  | cons c cs ih =>
    rcases split_port c s with ⟨b,rfl⟩|⟨u,rfl⟩
    · exact new_gate g i k b
    have hv := (lift_valid g.head _ _).mp hs
    have r := ih g.tail hv (i+1)
    cases u with
    | frame j => exact extend_frame g hv r
    | box h b => exact extend_box c r

theorem box_lower (g : Schedule m cs) (hs : (Port.box h b).Valid m cs.length)
    (hp : (localPath k i cs (.box h b)).Has p) : layerY i<p.2 := by
  have r := routed g hs i k
  have u := (r.bounds _ hp).ymin
  by_cases e : p.2=layerY i
  · rw [r.top _ hp e]
    have l := offset_bound k
    cases b <;> simp [sourceAt,south,west,center,layerY,H] <;> omega
  omega

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.routed
#print axioms RibbonLayout.Bridge.box_lower
