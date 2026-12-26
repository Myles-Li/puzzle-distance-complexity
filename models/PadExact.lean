-- SPDX-License-Identifier: MIT
-- 固定附加代价 c 的阈值判定。旧盘非平凡且初末空格均在标准角。
import PadCrop
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled)
namespace MDPad
set_option maxHeartbeats 1000000
variable {n t k a b c : Nat} {X Y : Normal n}

theorem split {A : Type} {R : A → A → Prop} {x y : A}
    (w : Walk R x k y) (eq : k=a+b) : ∃ z, Walk R x a z ∧ Walk R z b y := by
  subst k
  induction b generalizing y with
  | zero => exact ⟨y,w,.root⟩
  | succ b ih =>
    rw [←Nat.add_assoc] at w
    cases w with
    | snoc p e =>
      obtain ⟨z,l,r⟩ := ih p
      exact ⟨z,l,.snoc r e⟩

theorem parity_step (e : RealEdge n X Y) :
    Geo.score n X=Geo.score n Y+1 ∨ Geo.score n Y=Geo.score n X+1 := by
  obtain ⟨ok,_,near,move,i,hit⟩ := e
  let F := Geo.weight (rowGoal n) X
  let G := Geo.weight (rowGoal n) Y
  have book := Belt.transfer F G (Geo.labels n) (Geo.clean_labels n) i
    (Geo.complete_labels n i) (by
      intro j ne
      have away : X.1 j≠Y.2 := fun h => ne (ok.unique _ _ (h.trans hit.symm))
      simp only [F,G,Geo.weight,move,scatter,if_neg away])
  have act : F i=G i+1 ∨ G i=F i+1 := by
    simp only [F,G,Geo.weight,Geo.md,move,scatter,hit,if_true]
    unfold Adj at near
    omega
  change total ((Geo.labels n).map F)=total ((Geo.labels n).map G)+1 ∨
    total ((Geo.labels n).map G)=total ((Geo.labels n).map F)+1
  omega

theorem parity (w : Walk (RealEdge n) X k Y) :
    ∃ j : Nat, k+Geo.score n Y=Geo.score n X+2*j := by
  induction w with
  | root => exact ⟨0,by omega⟩
  | snoc _ e ih =>
    obtain ⟨j,h⟩ := ih
    rcases parity_step e with good|bad
    · exact ⟨j,by omega⟩
    exact ⟨j+1,by omega⟩

theorem trim (ok : Filled n X) (blank : X.2=corner n) (nz : 0<Geo.score n X)
    (w : Walk (RealEdge (n+t)) (pad t X) k (rowGoal (n+t))) :
    Geo.score n X+2*t≤k ∧
    (k≤Geo.score n X+2*t+1 → Walk (RealEdge n) X (Geo.score n X) (rowGoal n)) := by
  have hn : 0<n := by have h := ok.1.blank; unfold InBoard at h; omega
  have back {V : Normal (n+t)} {r : Nat}
      (p : Walk (RealEdge (n+t)) V r (rowGoal (n+t))) (small : r≤t) :
      Geo.md (corner (n+t)) V.2≤r ∧ Copy (rowGoal n) V := by
    apply before (goal_full hn) rfl _ small
    rw [pad_goal]
    exact reverse_path p
  have long : 2*t<k := by
    by_cases h : 2*t<k
    · exact h
    obtain ⟨U,p,q⟩ := split (a:=min k t) (b:=k-min k t) w (by omega)
    have u := copy_debt (before ok blank p (by omega)).2
    have v := copy_debt (back q (by omega)).2
    rw [Geo.zero_score] at v
    omega
  obtain ⟨U,p,r⟩ := split (a:=t) (b:=(k-2*t)+t) w (by omega)
  obtain ⟨V,m,q⟩ := split (a:=k-2*t) (b:=t) r rfl
  obtain ⟨near,first⟩ := before ok blank p (Nat.le_refl _)
  obtain ⟨endNear,last⟩ := back q (Nat.le_refl _)
  obtain ⟨low,tight⟩ := accounts n t m
  have u := copy_debt first
  have v := copy_debt last
  rw [Geo.zero_score] at v
  refine ⟨by omega,?_⟩
  intro cap
  obtain ⟨l,h⟩ := parity w
  rw [Geo.zero_score,score] at h
  have eq : k-2*t=Geo.score n X := by omega
  obtain ⟨projected,_⟩ := tight (copy_good first ok) (by omega)
  obtain ⟨a,b⟩ := ends projected (by omega)
  have left : crop n t U=X :=
    Prod.ext (copy_crop first) ((corner_only a near).trans blank.symm)
  have right : crop n t V=rowGoal n :=
    Prod.ext (copy_crop last) (corner_only b endNear)
  rw [left,right,eq] at projected
  exact projected

def Within (X : Normal n) (c : Nat) :=
  ∃ k, Walk (RealEdge n) X k (rowGoal n) ∧ k≤Geo.score n X+c

theorem threshold (c : Nat) (ok : Filled n X) (blank : X.2=corner n)
    (nz : 0<Geo.score n X) :
    Within (pad (c/2) X) c ↔ Walk (RealEdge n) X (Geo.score n X) (rowGoal n) := by
  constructor
  · rintro ⟨k,w,h⟩
    rw [score] at h
    exact (trim ok blank nz w).2 (by omega)
  intro h
  refine ⟨_,extend (c/2) ok blank h,?_⟩
  rw [score]
  omega

-- 总有附带 M+2 的走法时，填充后的最短长度仍是恰隔两步的两个候选值。
theorem gap (t : Nat) (ok : Filled n X) (blank : X.2=corner n)
    (nz : 0<Geo.score n X) (extra : Walk (RealEdge n) X (Geo.score n X+2) (rowGoal n)) :
    let D := pad t X
    let K := Geo.score (n+t) D+2*t
    Walk (RealEdge (n+t)) D (K+2) (rowGoal (n+t)) ∧
    (Exact (RealEdge (n+t)) D (rowGoal (n+t)) K ↔
      Walk (RealEdge n) X (Geo.score n X) (rowGoal n)) ∧
    (Exact (RealEdge (n+t)) D (rowGoal (n+t)) (K+2) ↔
      ¬ Walk (RealEdge n) X (Geo.score n X) (rowGoal n)) := by
  dsimp only
  rw [score]
  have w := extend t ok blank extra
  rw [show Geo.score n X+2+2*t=Geo.score n X+2*t+2 by omega] at w
  refine ⟨w,⟨fun e => (trim ok blank nz e.1).2 (by omega),fun h =>
    ⟨extend t ok blank h,fun _ v => (trim ok blank nz v).1⟩⟩,?_⟩
  constructor
  · intro e h
    have a := e.2 _ (extend t ok blank h)
    omega
  intro h
  refine ⟨w,?_⟩
  intro k v
  by_cases a : k≤Geo.score n X+2*t+1
  · exact (h ((trim ok blank nz v).2 a)).elim
  omega

#print axioms parity
#print axioms trim
#print axioms threshold
#print axioms gap
end MDPad

