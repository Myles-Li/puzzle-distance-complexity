-- SPDX-License-Identifier: MIT
import TilePath

/-!
局部线图验证器。仅检查直线段包围盒、端点和交口旁的四条单位边。
-/
namespace Tiles
open Coarse TileCharge
structure Trace where
  num : Nat
  start : Cell
  tail : List Cell
  deriving DecidableEq

structure Chart where
  lines : List Trace
  gates : List Fork
  exits : List (Port × Nat)
  root : Bool := false

namespace Chart

def caps (a : Chart) :=
  a.gates.map Fork.pos ++ if a.root then [source,elbow] else []

def line (a : Chart) (i : Nat) : EdgeSet := fun x y =>
  ∃ l, l∈a.lines ∧ l.num=i ∧ ink l.start l.tail x y

def has (a : Chart) (i : Nat) (p q : Cell) :=
  a.lines.any (fun l => decide (l.num=i) && inkTest l.start l.tail p q)

def emptyEdge (a : Chart) (p q : Cell) :=
  a.lines.all (fun l => !inkTest l.start l.tail p q)

def passes (a : Chart) (p : Port) (i : Nat) :=
  let b := p.foot
  let k : Int := if p.hi then -1 else 1
  a.has i b (if p.axis then (b.1,b.2+k) else (b.1+k,b.2))

def gateOK (a : Chart) (g : Fork) :=
  decide (Indoor g.pos) && a.has g.w g.pos (westOf g.pos) &&
  a.has g.e g.pos (eastOf g.pos) && a.has g.n g.pos (northOf g.pos) &&
  a.has g.s g.pos (southOf g.pos)

def pairs (a : Chart) (l t : Trace) :=
  decide (l=t) || (decide (l.num≠t.num) && separate a.caps l.start t.start t.tail l.tail)

def centerOK (a : Chart) :=
  a.has 0 source east && a.has 3 source south &&
  a.has 1 elbow (eastOf elbow) && a.has 2 elbow (southOf elbow) &&
  a.emptyEdge elbow (westOf elbow) && a.emptyEdge elbow (northOf elbow)

def ok (a : Chart) :=
  (a.lines.all (fun l => tidy a.caps l.start l.tail && a.lines.all (a.pairs l))) &&
  (a.gates.all a.gateOK) &&
  (a.exits.all (fun z => a.passes z.1 z.2)) &&
  (if a.root then a.centerOK && a.gates.isEmpty else true)

variable {a : Chart} {i j : Nat} {x y z : Cell} {l t : Trace} {g : Fork} {p : Port}

theorem has_correct : a.has i x y = true ↔ a.line i x y := by
  simp [has,List.any_eq_true,ink_ok,line]

theorem empty_correct (h : a.emptyEdge x y=true) : ¬a.line i x y := by
  simp only [emptyEdge,List.all_eq_true,Bool.not_eq_true] at h
  rintro ⟨u,m,_,e⟩
  have bad := h u m
  rw [ink_ok.mpr e] at bad
  contradiction

theorem line.flip (e : a.line i x y) : a.line i y x := by
  obtain ⟨u,m,n,h⟩ := e
  exact ⟨u,m,n,ink_flip h⟩

theorem examined (h : a.ok=true) (m : l∈a.lines) :
    tidy a.caps l.start l.tail=true ∧
    ∀ t, t∈a.lines → l=t ∨
      (l.num ≠ t.num ∧ separate a.caps l.start t.start t.tail l.tail=true) := by
  simp only [ok,pairs,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1 l m

theorem shape (h : a.ok=true) (e : a.line i x y) : Local x ∧ Adj x y := by
  obtain ⟨u,m,_,k⟩ := e
  exact tidy_shape (examined h m).1 k

theorem apart (h : a.ok=true) (e : a.line i x y) (f : a.line j x z)
    (d : i≠j) : x∈a.caps ∧ y≠z := by
  obtain ⟨u,m,rfl,k⟩ := e
  obtain ⟨v,n,rfl,k'⟩ := f
  rcases (examined h m).2 _ n with rfl|g
  · exact False.elim (d rfl)
  exact separate_ok g.2 k k'

theorem owner (h : a.ok=true) (e : a.line i x y) (f : a.line j x y) : i=j := by
  by_cases d : i=j
  · exact d
  exact False.elim ((apart h e f d).2 rfl)

theorem recover (h : a.ok=true) (m : l∈a.lines) (e : a.line l.num x y) :
    ink l.start l.tail x y := by
  obtain ⟨v,n,s,g⟩ := e
  rcases (examined h m).2 _ n with rfl|k
  · exact g
  exact False.elim (k.1 s.symm)

theorem used (h : a.ok=true) (m : l∈a.lines) :
    ∃ q, a.line l.num l.start q := by
  obtain ⟨⟨q,e⟩,_⟩ := tidy_join (examined h m).1 (U:=fun _ => True) (F:=fun _ _ => True)
    (fun _ _ => trivial) ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  exact ⟨q,l,m,rfl,e⟩

theorem connected (h : a.ok=true) {U : Cell → Prop} {F : EdgeSet}
    (safe : ∀ z, z∉a.caps → U z) (co : Coherent (a.line i) U F) :
    Uniform (a.line i) F := by
  intro s t u v f e b
  obtain ⟨l,m,rfl,k⟩ := f
  have co' : Coherent (ink l.start l.tail) U F := co.sub (fun _ _ g => ⟨l,m,rfl,g⟩)
  exact (tidy_join (examined h m).1 safe co').2 s t u v k (recover h m e) b

theorem gate (h : a.ok=true) (m : g∈a.gates) :
    Indoor g.pos ∧ a.line g.w g.pos (westOf g.pos) ∧ a.line g.e g.pos (eastOf g.pos) ∧
    a.line g.n g.pos (northOf g.pos) ∧ a.line g.s g.pos (southOf g.pos) := by
  simp only [ok,gateOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,has_correct] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h.1.1.2 g m
  exact ⟨a,b,c,d,e⟩

theorem adjacent (e : Adj x y) :
    y=westOf x ∨ y=eastOf x ∨ y=northOf x ∨ y=southOf x := by
  unfold Adj at e
  unfold westOf eastOf northOf southOf
  rcases y with ⟨u,v⟩
  simp only [Prod.mk.injEq]
  omega

def tint (g : Fork) (f : Nat → Nat) : Fork := ⟨g.pos,f g.w,f g.e,f g.n,f g.s⟩

theorem pin (h : a.ok=true) (m : g∈a.gates) (f : Nat → Nat) :
    (tint g f).pin x j ↔ ∃ i, a.line i g.pos x ∧ f i=j := by
  obtain ⟨_,w,e,n,s⟩ := gate h m
  change ((x=westOf g.pos ∧ j=f g.w) ∨ (x=eastOf g.pos ∧ j=f g.e) ∨
    (x=northOf g.pos ∧ j=f g.n) ∨ (x=southOf g.pos ∧ j=f g.s)) ↔ _
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨_,w,rfl⟩
    · exact ⟨_,e,rfl⟩
    · exact ⟨_,n,rfl⟩
    · exact ⟨_,s,rfl⟩
  · rintro ⟨i,l,rfl⟩
    rcases adjacent (shape h l).2 with rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,congrArg f (owner h l w)⟩
    · exact .inr (.inl ⟨rfl,congrArg f (owner h l e)⟩)
    · exact .inr (.inr (.inl ⟨rfl,congrArg f (owner h l n)⟩))
    · exact .inr (.inr (.inr ⟨rfl,congrArg f (owner h l s)⟩))

theorem center (h : a.ok=true) (m : a.root=true) :
    a.line 0 source east ∧ a.line 3 source south ∧
    a.line 1 elbow (eastOf elbow) ∧ a.line 2 elbow (southOf elbow) ∧
    (∀ i, ¬a.line i elbow (westOf elbow)) ∧ (∀ i, ¬a.line i elbow (northOf elbow)) ∧
    a.gates=[] := by
  simp only [ok,centerOK,m,↓reduceIte,Bool.and_eq_true,has_correct] at h
  obtain ⟨⟨⟨⟨⟨⟨a',b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h.2
  refine ⟨a',b,c,d,fun _ => empty_correct e,fun _ => empty_correct f,?_⟩
  cases k : a.gates
  · rfl
  rw [k] at g
  contradiction

theorem bend (h : a.ok=true) (m : a.root=true) (e : a.line i elbow y) :
    (y=eastOf elbow ∧ i=1) ∨ (y=southOf elbow ∧ i=2) := by
  obtain ⟨_,_,r,d,w,n,_⟩ := center h m
  rcases adjacent (shape h e).2 with rfl|rfl|rfl|rfl
  · exact False.elim (w _ e)
  · exact .inl ⟨rfl,owner h e r⟩
  · exact False.elim (n _ e)
  · exact .inr ⟨rfl,owner h e d⟩

theorem start (h : a.ok=true) (m : a.root=true) (e : a.line i source y) :
    (y=east ∧ i=0) ∨ (y=south ∧ i=3) := by
  obtain ⟨r,d,_⟩ := center h m
  have loc := (shape h e.flip).1
  rcases adjacent (shape h e).2 with rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : ¬Local (westOf source)) loc)
  · exact .inl ⟨rfl,owner h e r⟩
  · exact False.elim ((by decide : ¬Local (northOf source)) loc)
  · exact .inr ⟨rfl,owner h e d⟩

theorem inAppend {α : Type} (x : α) (l r : List α) : x ∈ l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem caps_iff : x∈a.caps ↔ (∃ g, g∈a.gates ∧ g.pos=x) ∨
    (a.root=true ∧ (x=source ∨ x=elbow)) := by
  cases h : a.root <;> simp [caps,h,inAppend]

theorem foot (h : a.ok=true) (p : Port) : p.foot∉a.caps := by
  have outside : ¬Indoor p.foot ∧ p.foot≠source ∧ p.foot≠elbow := by
    rcases p with ⟨ax,hi,i⟩
    cases ax <;> cases hi <;> simp [Indoor,Port.foot,source,elbow] <;> omega
  intro m
  rcases caps_iff.mp m with ⟨g,k,e⟩|⟨_,e|e⟩
  · exact outside.1 (e ▸ (gate h k).1)
  · exact outside.2.1 e
  · exact outside.2.2 e

theorem outlet (h : a.ok=true) (m : (p,i)∈a.exits) :
    (∃ q, a.line i p.foot q) ∧ ∀ k q, a.line k p.foot q → k=i := by
  have checked := h
  simp only [ok,Bool.and_eq_true,List.all_eq_true] at checked
  have f := checked.1.2 (p,i) m
  simp only [passes,has_correct] at f
  refine ⟨⟨_,f⟩,?_⟩
  intro k q e
  by_cases a' : k=i
  · exact a'
  exact False.elim ((foot h p)
    (apart h e f a').1)

end Chart
end Tiles

