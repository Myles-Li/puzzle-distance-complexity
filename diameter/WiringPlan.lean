-- SPDX-License-Identifier: MIT
-- 任意按局部规则展开的布线程序。所有归纳步骤都有实际端口置换和选弧算法。
-- 只在几何部分需要选择绕行次序。这里另给不要求平面性的顺序展开算法。
import Crossing
namespace ArcNet
open Marked Wire Wire.Site DirectedTRVB
variable {A B : Type}


-- 多列横档中，0、2 行从右向左，1、3 行从左向右。
-- 每加一列，交换第 0、2 行新旧的匹配点编号，使下一列总从图面右侧继续接入。
namespace Fork

def flipRow : Site (Site A) → Site (Site A)
  | old top => top
  | top => old top
  | old low => low
  | low => old low
  | v => v

theorem flip_twice (v : Site (Site A)) : flipRow (flipRow v) = v := by
  cases v with
  | old x => cases x <;> rfl
  | _ => rfl

def alternate : Iso (Site (Site A)) (Site (Site A)) :=
  ⟨flipRow,flipRow,flip_twice,flip_twice⟩

theorem flip_inj : Injective (@flipRow A) := by
  intro u v h
  simpa [flip_twice] using congrArg flipRow h

def column (f : Network (Site A)) := alternate.relabel (Fork.add f)
def vertical (p : Pair (Site A)) (r : List (Pair (Site A))) :=
  (more p r).map (fun s => s.move flipRow flip_inj)

def slot (x : Site A) := flipRow (tag x)
def newBits (k : Arc (Site A) → Bool) (p : Pair (Site A)) :=
  alternate.push (Fork.extend k (crossingBits k p))

theorem carried (k : Arc (Site A) → Bool) (p : Pair (Site A)) (e : Arc (Site A)) :
    newBits k p (mapArc slot e) = k e := by
  change alternate.push _ (alternate.edge (image e)) = _
  rw [Iso.push,Iso.leftEdge,main_value]

theorem column_forward {f : Network (Site A)} {k : Arc (Site A) → Bool}
    {p : Pair (Site A)} {r : List (Pair (Site A))}
    (h : Full f k) (ok : Good k (p::r)) :
    Full (column f) (newBits k p) ∧ Good (newBits k p) (vertical p r) := by
  obtain ⟨a,b⟩ := cross_forward h ok
  refine ⟨alternate.pushed a,(good_map _ _ _ _).mpr ?_⟩
  have eq : (fun x => newBits k p (mapArc flipRow x)) = Fork.extend k (crossingBits k p) := by
    funext x
    change alternate.push _ (alternate.edge x) = _
    rw [Iso.push,Iso.leftEdge]
  rw [eq]
  exact b

theorem column_back {f : Network (Site A)} {q : Arc (Site (Site A)) → Bool}
    {p : Pair (Site A)} {r : List (Pair (Site A))}
    (h : Full (column f) q) (ok : Good q (vertical p r)) :
    Full f (fun e => q (mapArc slot e)) ∧ Good (fun e => q (mapArc slot e)) (p::r) :=
  cross_reverse (alternate.pulled (g := Fork.add f) h)
    ((good_map _ _ _ flip_inj).mp ok)

theorem slot_inj : Injective (@slot A) := fun {_ _} h => tag_inj (flip_inj h)

theorem column_simple {f : Network (Site A)} (h : Loopless f) : Loopless (column f) := by
  intro e eq
  have q := congrArg flipRow eq
  change flipRow (flipRow (target (Fork.add f) (alternate.back e))) = flipRow e.1 at q
  rw [flip_twice] at q
  exact Fork.loopless h (alternate.back e) q

end Fork

inductive Plan {A : Type} (g : Network A) (ps : List (Pair A)) :
    {B : Type} → Network B → List (Pair B) → (A → B) → Type 1 where
  | start : Plan g ps g ps id
  | reorder {B : Type} {f : Network B} {r s : List (Pair B)} {φ : A → B}
      (prev : Plan g ps f r φ) (same : ∀ p, p ∈ r ↔ p ∈ s) :
      Plan g ps f s φ
  | tie {B : Type} [DecidableEq B] {f : Network B} {p : Pair B}
      {r : List (Pair B)} {s : List (Pair (Site B))} {φ : A → B}
      (prev : Plan g ps f (p :: r) φ) (rt : Routed p r s) :
      Plan g ps (Wire.add f p) s (fun x => old (φ x))
  | cross {B : Type} {f : Network (Site B)} {p : Pair (Site B)}
      {r : List (Pair (Site B))} {φ : A → Site B}
      (prev : Plan g ps f (p :: r) φ) :
      Plan g ps (Fork.column f) (Fork.vertical p r) (fun x => Fork.slot (φ x))

namespace Plan
variable {g : Network A} {ps : List (Pair A)} {f : Network B}
    {qs : List (Pair B)} {φ : A → B}

def fill {B : Type} {f : Network B} {qs : List (Pair B)} {φ : A → B}
    (plan : Plan g ps f qs φ) (k : Arc A → Bool) : Arc B → Bool :=
  match plan with
  | .start => k
  | .reorder prev _ => fill prev k
  | @Plan.tie _ _ _ _T _eq _F _p _r _s _φ0 prev _rt => Wire.extend _p (fill prev k)
  | .cross (p := p) prev =>
    let z := fill prev k
    Fork.newBits z p

def project (φ : A → B) (q : Arc B → Bool) (e : Arc A) := q (mapArc φ e)

theorem preserved (plan : Plan g ps f qs φ) (k : Arc A → Bool) :
    project φ (plan.fill k) = k := by
  induction plan with
  | start => rfl
  | reorder _ _ ih => exact ih
  | tie _ _ ih => exact ih
  | @cross B f p r φ prev ih =>
    funext e
    exact (Fork.carried _ _ (mapArc φ e)).trans (congrFun ih e)

theorem forward (plan : Plan g ps f qs φ) {k : Arc A → Bool}
    (h : Full g k) (ok : Good k ps) :
    Full f (plan.fill k) ∧ Good (plan.fill k) qs := by
  induction plan with
  | start => exact ⟨h,ok⟩
  | reorder _ same ih =>
    exact ⟨ih.1,fun p hp => ih.2 p ((same p).mpr hp)⟩
  | tie _ rt ih =>
    obtain ⟨ne,rest⟩ := good_cons.mp ih.2
    exact ⟨Wire.insert ih.1 ne,(routed_good rt _).mpr rest⟩
  | cross _ ih => exact Fork.column_forward ih.1 ih.2

theorem backward (plan : Plan g ps f qs φ) {q : Arc B → Bool}
    (h : Full f q) (ok : Good q qs) :
    Full g (project φ q) ∧ Good (project φ q) ps := by
  induction plan with
  | start => exact ⟨h,ok⟩
  | reorder _ same ih =>
    exact ih h (fun p hp => ok p ((same p).mp hp))
  | @tie B _ f p r s φ _ rt ih =>
    obtain ⟨old,ne⟩ := Wire.project h
    have agree := (local_reverse f p h).2
    have res : Good (Wire.extend p (read q)) s := agree.symm ▸ ok
    exact ih old (good_cons.mpr ⟨ne,(routed_good rt _).mp res⟩)
  | cross _ ih =>
    obtain ⟨old,rest⟩ := Fork.column_back h ok
    exact ih old rest

theorem one_to_one (plan : Plan g ps f qs φ) : Injective φ := by
  induction plan with
  | start => exact fun {_ _} h => h
  | reorder _ _ ih => exact ih
  | tie _ _ ih => exact fun {_ _} h => ih (old_inj h)
  | cross _ ih => exact fun {_ _} h => ih (Fork.slot_inj h)

theorem simple (plan : Plan g ps f qs φ) (h : Loopless g) : Loopless f := by
  induction plan with
  | start => exact h
  | reorder _ _ ih => exact ih
  | tie _ _ ih => exact Wire.loopless ih _
  | cross _ ih => exact Fork.column_simple ih

def sites (e : Enum A) : Enum (Site A) where
  seq := top :: high :: low :: bot :: e.seq.map old
  every := by
    intro v
    cases v <;> simp [List.mem_map,e.every]
  clean := by
    have h : Apart (e.seq.map old) := by
      have go (l : List A) (hl : Apart l) : Apart (l.map old) := by
        induction l with
        | nil => trivial
        | cons x l ih =>
          obtain ⟨hx,ht⟩ := hl
          exact ⟨fun mem => by
            obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
            exact hx ((Site.old.inj eq) ▸ hy),ih ht⟩
      exact go _ e.clean
    simp [Apart,h,List.mem_map]

def vertices {B : Type} {f : Network B} {qs : List (Pair B)} {φ : A → B}
    (plan : Plan g ps f qs φ) (e : Enum A) : Enum B :=
  match plan with
  | .start => e
  | .reorder prev _ => vertices prev e
  | @Plan.tie _ _ _ _T _eq _F _p _r _s _φ0 prev _rt => sites (vertices prev e)
  | .cross prev => sites (vertices prev e)

def ties {B : Type} {f : Network B} {qs : List (Pair B)} {φ : A → B}
    (plan : Plan g ps f qs φ) : Nat :=
  match plan with
  | .start => 0
  | .reorder prev _ => ties prev
  | @Plan.tie _ _ _ _T _eq _F _p _r _s _φ0 prev _rt => ties prev + 1
  | .cross prev => ties prev

def columns {B : Type} {f : Network B} {qs : List (Pair B)} {φ : A → B}
    (plan : Plan g ps f qs φ) : Nat :=
  match plan with
  | .start => 0
  | .reorder prev _ => columns prev
  | @Plan.tie _ _ _ _T _eq _F _p _r _s _φ0 prev _rt => columns prev
  | .cross prev => columns prev + 1

theorem size (plan : Plan g ps f qs φ) (e : Enum A) :
    (plan.vertices e).seq.length = e.seq.length + 4 * (plan.ties + plan.columns) := by
  have more {T : Type} (a : Enum T) : (sites a).seq.length = a.seq.length + 4 := by
    simp [sites]
  induction plan with
  | start => simp [vertices,ties,columns]
  | reorder _ _ ih => exact ih
  | tie _ _ ih =>
    rw [vertices,more,ties,columns,ih]
    omega
  | cross _ ih =>
    rw [vertices,more,ties,columns,ih]
    omega

-- 不限制平面性时，总可直接依次插入异或件。保留所有指定原端口。
structure Done (g : Network A) (ps : List (Pair A)) where
  T : Type
  eq : DecidableEq T
  net : Network T
  mark : A → T
  plan : Plan g ps net [] mark

def finish {B : Type} {f : Network B} {qs : List (Pair B)} {φ : A → B}
    [DecidableEq B] (plan : Plan g ps f qs φ) : Done g ps :=
  match qs with
  | [] => ⟨B,inferInstance,f,φ,plan⟩
  | p :: r => finish (plan.tie (lead_routed p r))
termination_by qs.length
decreasing_by
  change (lead r).length < (p::r).length
  simp [lead]

def sequential [DecidableEq A] (g : Network A) (ps : List (Pair A)) : Done g ps :=
  finish (Plan.start (g := g) (ps := ps))

end Plan
end ArcNet

