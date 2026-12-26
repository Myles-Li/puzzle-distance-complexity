-- SPDX-License-Identifier: MIT
import TileChart
/-!
局部检查完毕后，装配者只须给出端口配对、交口命名以及每根线条的管号。
-/
namespace Tiles
open Coarse TileCharge
namespace Chart
def seek (p : Port) : List (Port × Nat) → Option Nat
  | [] => none
  | (q,i)::zs => if p=q then some i else seek p zs

theorem lookup {p : Port} {xs : List (Port × Nat)} {i : Nat}
    (h : seek p xs = some i) : (p,i)∈xs := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨q,j⟩ := z
    simp only [seek] at h
    split at h
    · simp_all
    · exact List.mem_cons.mpr (.inr (ih h))

theorem found {p : Port} {xs : List (Port × Nat)} {i : Nat}
    (h : (p,i)∈xs) : ∃ j, seek p xs = some j := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨q,j⟩ := z
    simp only [seek]
    split
    · exact ⟨_,rfl⟩
    · simp_all

def port (a : Chart) (p : Port) := seek p a.exits

theorem port_iff {a : Chart} {p : Port} {i : Nat}
    (h : a.ok=true) : a.port p = some i ↔ (p,i)∈a.exits := by
  refine ⟨lookup,?_⟩
  intro m
  obtain ⟨j,hj⟩ := found m
  obtain ⟨q,e⟩ := (outlet h (lookup hj)).1
  rw [(outlet h m).2 j q e] at hj
  exact hj

def nums (a : Chart) := a.lines.map Trace.num
theorem inNums {a : Chart} {i : Nat}
    (h : a.ok=true) : i∈a.nums ↔ ∃ p q, a.line i p q := by
  simp only [nums,List.mem_map]
  constructor
  · rintro ⟨l,m,rfl⟩
    exact ⟨l.start,used h m⟩
  · rintro ⟨p,q,l,m,e,_⟩
    exact ⟨l,m,e⟩
end Chart

structure Mosaic where
  tile : Cell → Chart
  tint : Cell → Nat → Nat
  real : Nat → Prop
  box : Nat → Cell
  gate : Nat → Fork

namespace Mosaic
def develop (g : Mosaic) : Map :=
  ⟨fun b => (g.tile b).line,g.tint,fun b => (g.tile b).port,g.real,g.box,
   fun v => Chart.tint (g.gate v) (g.tint (g.box v))⟩

def Paired (g : Mosaic) :=
  ∀ b p i, (p,i) ∈ (g.tile b).exits →
    ∃ k, (p.flip,k) ∈ (g.tile (p.neighbor b)).exits ∧
    g.tint b i = g.tint (p.neighbor b) k

structure Sound (g : Mosaic) (m : Int) (P : Nat) (Q : Bool → Nat) : Prop where
  ok : ∀ b, (g.tile b).ok=true
  range : ∀ b i, i ∈ (g.tile b).nums → InRange m b
  corner : ∀ b, (g.tile b).root=true ↔ b=source
  dyes : g.tint source 0=Q false ∧ g.tint source 1=P ∧
    g.tint source 2=P ∧ g.tint source 3=Q true
  left : ∀ v, g.real v → g.gate v∈(g.tile (g.box v)).gates
  onto : ∀ b h, h∈(g.tile b).gates → ∃ v, g.real v ∧ g.box v=b ∧ g.gate v=h
  unique : ∀ v w, g.real v → g.real w → g.box v=g.box w →
    (g.gate v).pos=(g.gate w).pos → v=w
  paired : g.Paired

variable {g : Mosaic} {m : Int} {P i j : Nat} {Q : Bool → Nat} {b x y z : Cell}

theorem touch : g.develop.Touch b i x y ↔ (g.tile b).line i x y :=
  ⟨fun h => h.elim id Chart.line.flip,fun e => Or.inl e⟩

theorem uses (h : (g.tile b).ok=true) : g.develop.Used b i ↔ i∈(g.tile b).nums := by
  simp only [Map.Used,touch,Chart.inNums h]

theorem Sound.root (h : g.Sound m P Q) : (g.tile source).root=true :=
  (h.corner _).mpr rfl

theorem Sound.free (h : g.Sound m P Q) (f : x∉(g.tile b).caps) :
    g.develop.Free b x := by
  constructor
  · rintro ⟨v,m,e,d⟩
    change g.box v=b at e
    subst b
    exact f (Chart.caps_iff.mpr (.inl ⟨_,h.left _ m,d⟩))
  · rintro rfl
    exact ⟨fun e => f (Chart.caps_iff.mpr (.inr ⟨h.root,.inl e⟩)),
      fun e => f (Chart.caps_iff.mpr (.inr ⟨h.root,.inr e⟩))⟩

theorem Sound.kink (h : g.Sound m P Q) (e : (g.tile source).line i elbow y) :
    (y=eastOf elbow ∨ y=southOf elbow) ∧ g.tint source i=P := by
  rcases Chart.bend (h.ok _) h.root e with ⟨eq,rfl⟩|⟨eq,rfl⟩
  · exact ⟨.inl eq,h.dyes.2.1⟩
  · exact ⟨.inr eq,h.dyes.2.2.1⟩

theorem Sound.verified (h : g.Sound m P Q) : g.develop.Verified m P Q := by
  refine ⟨?_,?_,?_,?_,h.unique,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b i p q e
    exact ⟨h.range _ _ ((uses (g:=g) (h.ok b)).mp ⟨p,q,e⟩),Chart.shape (h.ok b) (touch.mp e)⟩
  · intro b i k p q e f
    exact Chart.owner (h.ok b) (touch.mp e) (touch.mp f)
  · intro b i k p q r e f d
    have u := touch.mp e
    have v := touch.mp f
    have cap := (Chart.apart (h.ok b) u v (fun s => d (congrArg (g.tint b) s))).1
    rcases Chart.caps_iff.mp cap with ⟨l,m,rfl⟩|⟨m,rfl|rfl⟩
    · obtain ⟨w,m',a,c⟩ := h.onto _ _ m
      exact .inr ⟨w,m',a,show (g.gate w).pos=l.pos from congrArg Fork.pos c⟩
    · exact .inl ⟨(h.corner _).mp m,rfl⟩
    · have s := (h.corner _).mp m
      subst b
      exact False.elim (d ((h.kink u).2.trans (h.kink v).2.symm))
  · intro v hv
    have k := h.left _ hv
    obtain ⟨room,l,_⟩ := Chart.gate (h.ok _) k
    refine ⟨h.range _ (g.gate v).w ((Chart.inNums (h.ok _)).mpr ⟨_,_,l⟩),room,?_⟩
    intro e
    change g.box v=source at e
    rw [e] at k
    obtain ⟨_,_,_,_,_,_,empty⟩ := Chart.center (h.ok _) h.root
    rw [empty] at k
    contradiction
  · intro v hv q j
    simp only [touch]
    exact Chart.pin (h.ok _) (h.left _ hv) _
  · intro i q e
    rcases Chart.start (h.ok _) h.root (touch.mp e) with ⟨eq,rfl⟩|⟨eq,rfl⟩
    · exact .inl ⟨eq,h.dyes.1⟩
    · exact .inr ⟨eq,h.dyes.2.2.2⟩
  · intro i q e
    exact h.kink (touch.mp e)
  · intro t
    obtain ⟨a,b,c,d,_⟩ := Chart.center (h.ok _) h.root
    cases t
    · exact ⟨⟨0,touch.mpr a,h.dyes.1⟩,⟨1,touch.mpr c,h.dyes.2.1⟩⟩
    · exact ⟨⟨3,touch.mpr b,h.dyes.2.2.2⟩,⟨2,touch.mpr d,h.dyes.2.2.1⟩⟩
  · intro b p i e
    simp only [touch]
    exact Chart.outlet (h.ok _) ((Chart.port_iff (h.ok _)).mp e)
  · intro b p i e
    obtain ⟨k,u,c⟩ := h.paired b p i ((Chart.port_iff (h.ok _)).mp e)
    exact ⟨k,(Chart.port_iff (h.ok _)).mpr u,c⟩
  · intro b i F co ex p q k
    obtain ⟨s,t,l,z⟩ := ex
    simp only [Map.SegmentClosed,touch] at co
    exact Chart.connected (h.ok b) (fun _ => h.free) co _ _ _ _ (touch.mp l) (touch.mp k) z

#print axioms Sound.verified
end Mosaic
end Tiles

