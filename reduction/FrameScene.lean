-- SPDX-License-Identifier: MIT
import RibbonScene
import RibbonFullCore

/-! 主框、交换框与整桥的几何并。只用主框的 Valid 和交换列号界。
    未预设各区域互不相交。逻辑有向化在另一层进行。 -/
namespace RibbonLayout.Frame
open TileCharge Bridge Scene
variable {X C : Type} [DecidableEq X] [DecidableEq C]
variable {u : FrameSpec X C} {a : FrameDrawing X C} {cs : List Nat}
variable {p q : Cell} {m h i : Nat} {s : Port} {k : Fin 4}
variable {e : FrameArc X C} {b : Core.Arc}

def Middle (m n : Nat) (p : Cell) :=
  182≤p.1 ∧ p.1≤118+100*(m:Int) ∧ yTop<p.2 ∧ p.2<yBottom n

theorem Middle.box {n : Nat} (h : Middle m n p) : InBox (frameBound m n) p ∧ p≠origin := by
  unfold Middle yTop yBottom H at h
  constructor
  · unfold InBox frameBound H
    omega
  intro t
  rw [t] at h
  simp [origin] at h

theorem Middle.strict {n : Nat} (h : Middle m n p) :
    p.1≤200+100*(m:Int) ∧ yTop<p.2 ∧ p.2<yBottom n := by
  unfold Middle at h
  omega

theorem Middle.noPoint (r : FrameDrawing.Valid a u cs.length)
    (h : Middle u.columns cs.length p) (v : FrameVertex X C) : p≠a.loc v := by
  rintro e
  exact r.clear v (e ▸ h.strict)

theorem Middle.noArc (r : FrameDrawing.Valid a u cs.length)
    (h : Middle u.columns cs.length p) (k : (a.edge e).Has p) : False := by
  rcases Core.has_cases k with (start|stop)|inner
  · rw [r.head,FrameDrawing.startAt] at start
    split at start
    · exact h.box.2 start
    exact h.noPoint r _ start
  · exact h.noPoint r _ (stop.trans (r.tail _))
  exact r.avoid e p inner (.inl h.strict)

theorem corePoint (g : Schedule m cs) (hh : h<cs.length) (v : Core.Vertex) :
    Middle m cs.length (Core.point (center h (col cs h)) v) := by
  apply core_limits g hh
  have t := Core.point_inside (center h (col cs h)) v
  simp only [core,Core.inside] at t ⊢
  omega

theorem coreBound (g : Schedule m cs) (hh : h<cs.length)
    (hb : (Core.route (center h (col cs h)) b).Has p) : Middle m cs.length p :=
  core_limits g hh (Core.bounds hb)

theorem bridgeClosed (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (full cs k s).Has p) : belt m cs.length p := by
  obtain ⟨_,x,l,r,up,dn⟩ := full_body g hs hp
  by_cases top : p.2=yTop
  · obtain ⟨j,rfl,t⟩ := up top
    exact Or.inr ⟨j,hs,k,.inl t⟩
  by_cases bot : p.2=yBottom cs.length
  · obtain ⟨j,e,t⟩ := dn bot
    have h := target_valid g hs
    rw [e] at h
    exact Or.inr ⟨j,h,k,.inr t⟩
  exact Or.inl (by omega)

theorem bridge_meets_frame (r : FrameDrawing.Valid a u cs.length)
    (g : Schedule u.columns cs) (hs : s.Valid u.columns cs.length)
    (hp : (full cs k s).Has p) (fe : (a.edge e).Has p) :
    (a.edge e).End p ∧ ((∃ j, s=.frame j ∧ p=topPort j k) ∨
      (∃ j, target cs s=.frame j ∧ p=bottomPort cs.length j k)) := by
  refine ⟨(Core.has_cases fe).resolve_right (fun h =>
    r.avoid e p h (bridgeClosed g hs hp)),?_⟩
  obtain ⟨l,x,t,b,up,dn⟩ := full_body g hs hp
  by_cases high : p.2=yTop
  · exact Or.inl (up high)
  by_cases low : p.2=yBottom cs.length
  · exact Or.inr (dn low)
  have m : Middle u.columns cs.length p := ⟨l,x,by omega,by omega⟩
  exact False.elim (m.noArc r fe)


theorem coreAt (h : Nat) (cs : List Nat) (v : Core.Vertex) :
    core h (col cs h) (Core.point (center h (col cs h)) v) := by
  have := Core.point_inside (center h (col cs h)) v
  simp only [Core.inside,core] at *
  omega

theorem pointOne (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs)
    (v w : Place X C) (hv : v.ok cs.length) (hw : w.ok cs.length)
    (eq : loc a cs v = loc a cs w) : v=w := by
  cases v with
  | frame v =>
    cases w with
    | frame w => exact congrArg _ (r.unique v w eq)
    | box i w => exact False.elim ((corePoint g hw w).noPoint r v eq.symm)
  | box i v =>
    cases w with
    | frame w => exact False.elim ((corePoint g hv v).noPoint r w eq)
    | box j w =>
      simp only [Scene.loc] at eq
      have t := coreAt i cs v
      rw [eq] at t
      have ij := core_unique t (coreAt j cs w)
      subst j
      exact congrArg _ (Core.unique eq)

theorem noPoint (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs)
    (e : Piece X C) (he : e.ok u.columns cs.length) (p : Cell) (t : (line a cs e).Interior p) :
    p≠origin ∧ ∀ v : Place X C, v.ok cs.length → p≠loc a cs v := by
  cases e with
  | frame e =>
    refine ⟨(r.inner _ _ t).1,?_⟩
    intro v hv
    cases v with
    | frame v => exact (r.inner _ _ t).2 v
    | box i v =>
      intro eq
      subst p
      exact (corePoint g hv v).noArc r (interior_has t)
  | box i e =>
    obtain ⟨height,_⟩ := he
    have openAt := coreBound g height (b:=e) (interior_has t)
    refine ⟨openAt.box.2,?_⟩
    intro v hv
    cases v with
    | frame v => exact openAt.noPoint r v
    | box j v =>
      intro eq
      subst p
      have c : core i (col cs i) (loc a cs (.box j v)) :=
        Core.bounds (e:=e) (interior_has t)
      have same := core_unique c (coreAt j cs v)
      subst j
      exact Core.inner (e:=e) t v rfl
  | bridge s k =>
    have openAt : Middle u.columns cs.length p := full_open g he (k:=k) t
    refine ⟨openAt.box.2,?_⟩
    intro v hv
    cases v with
    | frame v => exact openAt.noPoint r v
    | box i v => exact full_point g he t hv v


theorem isolate (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs)
    {e f : Piece X C} (he : e.ok u.columns cs.length) (hf : f.ok u.columns cs.length)
    (t : (line a cs e).Interior p) (w : (line a cs f).Has p) : e=f := by
  cases e with
  | frame e =>
    cases f with
    | frame f =>
      by_cases eq : e=f
      · rw [eq]
      exact False.elim (not_end (r.simple _) t (r.meet _ _ _ (interior_has t) w eq).1)
    | box i b =>
      exact False.elim ((coreBound g hf.1 (b:=b) w).noArc r (interior_has t))
    | bridge s k =>
      exact False.elim (r.avoid _ _ t (bridgeClosed g hf (k:=k) w))
  | box i b =>
    cases f with
    | frame e =>
      exact False.elim ((coreBound g he.1 (b:=b) (interior_has t)).noArc r w)
    | box j c =>
      have l : core i (col cs i) p := Core.bounds (e:=b) (interior_has t)
      have s : core j (col cs j) p := Core.bounds (e:=c) w
      have same := core_unique l s
      subst j
      exact congrArg _ (Core.isolate (e:=b) (f:=c) t w)
    | bridge s k =>
      exact False.elim (full_internal_inner g hf (k:=k) w he.1 he.2 t)
  | bridge s k =>
    cases f with
    | frame e =>
      have openAt : Middle u.columns cs.length p := full_open g he (k:=k) t
      exact False.elim (openAt.noArc r w)
    | box i b => exact False.elim (full_internal g he (k:=k) t hf.1 hf.2 w)
    | bridge z j =>
      obtain ⟨rfl,rfl⟩ := full_disjoint g he hf (k:=k) (l:=j) (interior_has t) w
      rfl

theorem unit_aux (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs)
    {e f : Piece X C} (he : e.ok u.columns cs.length) (hf : f.ok u.columns cs.length)
    (t : (line a cs e).At p q) (w : (line a cs f).At p q)
    (wide : 2≤(line a cs e).len) : e=f := by
  obtain ⟨x,y⟩ := Core.at_has_both w
  exact (Core.at_interior t wide).elim (fun h => isolate r g he hf h x)
    (fun h => isolate r g he hf h y)

theorem unitOwner (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs)
    {e f : Piece X C} (he : e.ok u.columns cs.length) (hf : f.ok u.columns cs.length)
    (t : (line a cs e).At p q) (w : (line a cs f).At p q) : e=f := by
  cases e with
  | box _ _ => exact unit_aux r g he hf t w (Core.nice _ _).length
  | bridge _ _ => exact unit_aux r g he hf t w (full_length _ _ _)
  | frame e =>
    cases f with
    | box _ _ => exact (unit_aux r g hf he w t (Core.nice _ _).length).symm
    | bridge _ _ => exact (unit_aux r g hf he w t (full_length _ _ _)).symm
    | frame f => exact congrArg _ (r.owner _ _ _ _ t w)


theorem scene (r : FrameDrawing.Valid a u cs.length) (g : Schedule u.columns cs) :
    Scene.Valid a cs u.columns where
  vertices v hv := by
    cases v with
    | frame v => exact r.vertices v
    | box i v => exact (corePoint g hv v).box.1
  off v hv := by
    cases v with
    | frame v => exact r.off v
    | box i v => exact (corePoint g hv v).box.2
  unique := pointOne r g
  simple e he := by
    cases e with
    | frame e => exact r.simple e
    | box i b => exact (Core.nice _ b).simple
    | bridge s k => exact full_simple g he k
  bounds e he _ h := by
    cases e with
    | frame e => exact r.bounds e _ h
    | box i b => exact (coreBound g he.1 (b:=b) h).box.1
    | bridge s k => exact (full_inBox g he (k:=k) h).1
  inner := noPoint r g
  meet _ _ he hf _ t w ne := by
    exact ⟨(Core.has_cases t).resolve_right (fun u => ne (isolate r g he hf u w)),
      (Core.has_cases w).resolve_right (fun u => ne (isolate r g hf he u t).symm)⟩
  owner _ _ he hf _ _ := unitOwner r g he hf

#print axioms bridge_meets_frame
#print axioms scene

end RibbonLayout.Frame
