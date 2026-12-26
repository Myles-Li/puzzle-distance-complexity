-- SPDX-License-Identifier: MIT
-- 停在与 F 同行或同列的外路格，换位，执行实盘闭合游程，再原样换回。
import PayerJump
import PayerSlideBy
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis Nest
variable {n k h j i d q : Nat} {v : XY} {f g t : Flow}
  {room : Room n k h (edge q)} {r : Road n k h (edge q)} {l : Loom n k h}
  {x y : Normal n} {α : Number n} {axis : Bool}

theorem Loom.virtual (l : Loom n k h) (room : Room n k h (edge q)) (hj : j≤h) (hi : i<k)
    (full : Filled n y) (out : ¬region n k h y.2) (home : y.1 α=gateAt n j i)
    (line : mainAxis axis y.2=mainAxis axis (gateAt n j i)) :
    ∃ x X Y, Axis.Pair n axis α x X Y y ∧
      (∀ β,x.1 β=(l.net (y.1 β)).pos) ∧ Walk (RealEdge n) X (fee y l.net) Y := by
  let Y := Axis.exchange y α
  have fy : Filled n Y := exchange_full full _
  have by0 : Y.2=gateAt n j i := home
  obtain ⟨X,fx,bx,tiles,path⟩ := l.center_sound room hj hi
    (labels n) (clean_labels n) (complete_labels n) Y fy by0
  have used (β) : (l.centerLoop j i (Y.1 β)).cost=(l.net (y.1 β)).cost := by
    by_cases same : β=α
    · subst β
      have miss : y.2≠gateAt n j i := fun eq => out (eq.symm ▸ gate_inside hj hi)
      simp [Y,Axis.exchange,home,l.center_moves hj hi miss,l.net_out out,l.net_fixes]
    have miss : y.1 β≠gateAt n j i := fun eq => same (full.1.unique _ _ (eq.trans home.symm))
    simp [Y,Axis.exchange,same,l.center_moves hj hi miss]
  have atA : X.1 α=y.2 := by
    rw [tiles]
    have miss : y.2≠gateAt n j i := fun eq => out (eq.symm ▸ gate_inside hj hi)
    simp [Y,Axis.exchange,l.center_moves hj hi miss,l.net_out out]
  let x := Axis.exchange X α
  have same : x.2=y.2 ∧ x.1 α=y.1 α := ⟨atA,by simp [x,Axis.exchange,bx,home]⟩
  have price : total ((labels n).map (fun β => (l.centerLoop j i (Y.1 β)).cost)) =
      fee y l.net := total_eq_on (fun β _ => used β)
  refine ⟨x,X,Y,⟨exchange_full fx _,fx,fy,full,same,?_,(exchange_twice X α).symm,rfl⟩,?_,?_⟩
  · rwa [same.1,same.2,home]
  · intro β
    by_cases e : β=α
    · subst β
      rw [same.2,home,l.net_fixes]
    have miss : y.1 β≠gateAt n j i := fun eq => e (full.1.unique _ _ (eq.trans home.symm))
    simp [x,Y,Axis.exchange,e,tiles,l.center_moves hj hi miss]
  rw [←price]
  exact reverse_path path

theorem clean_total (room : Room n k h (edge q)) (r : Road n k h (edge q))
    (l : Loom n k h) (seal : Sealed (edge q) t) (metric : Metric t) :
    fee (rowGoal n) (compose (compose l.net r.base) t)=
      score n ((gate room r l).board (edge q,3) t) := by
  apply total_eq_on
  intro β _
  let v := (rowGoal n).1 β
  change (compose (compose l.net r.base) t v).cost=md v (t (send r l v)).pos
  by_cases on : region n k h v
  · have low := (region_valid room (l.net_in on)).2.2
    rw [send_in r l on,compose_assoc,compose]
    simp [r.base_idle (l.net_in on),compose,seal.1 _ (.inl low),l.exact_pay]
  rw [send_out r l on,compose_assoc,idle_before (l.net_out on)]
  obtain ⟨pay,rest⟩ := r.base_metric v
  rcases rest with still|⟨_,low⟩
  · simp [compose,pay,still,metric v,md]
  simp [compose,pay,seal.1 _ (.inl low)]

theorem clean_partial (room : Room n k h (edge q)) (r : Road n k h (edge q))
    (l : Loom n k h) (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (last : Sound n (1,1) (edge q,3) g)
    (route : Route n ((gate room r l).board (edge q,3) t) ((gate room r l).board (1,1) f)) :
    fee (rowGoal n) (compose (compose l.net r.base) f)≤score n ((gate room r l).board (1,1) f) := by
  let G := gate room r l
  let S := G.board (edge q,3) t
  let u := G.board (1,1) f
  have hit (α) : u.1 α=(compose (compose l.net r.base) f ((rowGoal n).1 α)).pos := rfl
  have full := clean_total room r l seal metric
  rw [←eq,←compose_assoc,fee_add hit] at full
  obtain ⟨v,_,blank,tiles,p⟩ := last (labels n) (clean_labels n) (complete_labels n) u route.2.1 rfl
  have same : v=S := by
    refine Prod.ext ?_ blank
    funext α
    simp only [tiles,S,u,LocalGate.board,←eq,compose]
  rw [same] at p
  have end_le : score n S≤score n u+fee u g :=
    md_walk (clean_labels n) (complete_labels n) (reverse_path p) (rowGoal n)
  rw [eq] at full
  change _+fee u g=score n S at full
  change _≤score n u
  omega

#print axioms Loom.virtual
#print axioms clean_total
#print axioms clean_partial
theorem gate_bypass (room : Room n k h (edge q)) (r : Road n k h (edge q)) (l : Loom n k h)
    (hj : j≤h) (hi : i<k) (axis : Bool) (lab : (rowGoal n).1 α=gateAt n j i)
    (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (upper : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (frozen : Above (edge q) f)
    (route : Route n ((gate room r l).board (edge q,3) t) ((gate room r l).board (1,1) f)) :
    Bypass n axis ((gate room r l).board (1,1) f) α := by
  let G := gate room r l
  let T := rowGoal n
  let u := G.board (1,1) f
  have pos : 0<n := by have := room.left;omega
  obtain ⟨d,bound,where_⟩ := r.match_axis room hj hi axis
  have ok := Nat.lt_of_le_of_lt bound r.last_bound
  let a := r.run d r.endIdx
  let c := r.run 0 d
  have pre : Sound n (n,n) (r.spot d) a := by
    have path := @Road.travel n k h r.endIdx d _ r bound r.last_bound
    rwa [r.last] at path
  have post : Sound n (r.spot d) (edge q,1) c := by
    have path := @Road.travel n k h d 0 _ r (Nat.zero_le d) ok
    rwa [r.start] at path
  obtain ⟨y,fy,by0,my,py⟩ := pre (labels n) (clean_labels n) (complete_labels n) T (goal_full pos) rfl
  have outside : ¬region n k h y.2 := by rw [by0];exact r.outside ok
  have same : y.1 α=gateAt n j i := by
    rw [my,lab]
    exact congrArg Token.pos (r.rest bound r.last_bound (gate_inside hj hi))
  rw [←by0] at where_
  obtain ⟨x,X,Y,pair,move,mid⟩ := l.virtual room hj hi fy outside same where_
  have stop := pair.same.1.trans by0
  obtain ⟨w,_,bw,mw,pw⟩ := (post.join upper) (labels n) (clean_labels n) (complete_labels n)
    x pair.outerLeft stop
  have hit (i) : x.1 i=(compose a l.net (T.1 i)).pos := by rw [move,my];rfl
  have clean : compose (compose a l.net) c=compose l.net r.base := r.whole l bound
  have endAt : w=u := by
    refine Prod.ext ?_ bw
    funext i
    change w.1 i=(f ((compose l.net r.base) (T.1 i)).pos).pos
    rw [mw,hit,←clean]
    rfl
  rw [endAt] at pw
  have bill := clean_partial room r l seal metric eq last route
  rw [←clean,compose_assoc (compose a l.net),fee_add hit,fee_add my] at bill
  refine ⟨?_,x,X,Y,y,fee x (compose c f),fee y l.net,fee T a,pair,
    reverse_path pw,mid,reverse_path py,?_⟩
  · change (f (send r l (T.1 α))).pos=T.1 α
    rw [lab,send_in r l (gate_inside hj hi),l.net_fixes]
    exact congrArg Token.pos (frozen _ (Int.le_of_lt (region_valid room (gate_inside hj hi)).2.2))
  change fee T a+fee y l.net+fee x (compose c f)≤score n u at bill
  change _≤score n u
  omega

#print axioms gate_bypass

-- MARKER
end Geo.Comb
