-- SPDX-License-Identifier: MIT
import SiteDesign

namespace Tiles.Job
open Coarse TileCharge Blocks DirectedTRVB Cubic RibbonLayout
variable {W : Type} [DecidableEq W] (j : Job W)

def plate : Site W → Tiles.Chart
  | .base => Blocks.first
  | .vertex (v,s) => j.node v s
  | .inner e i => j.relay e i

def color : Site W → Nat → Nat
  | .base => rootTint
  | .vertex (v,s) => j.nodeTint v s
  | .inner e i => j.relayTint e i

def picture : Mosaic where
  tile b := match j.a.lookup j.u b with
    | none => Blocks.void
    | some s => j.plate s
  tint b := match j.a.lookup j.u b with
    | none => fun _ => 0
    | some s => j.color s
  real := DirectedTRVB.real j.u
  box v := match atPos (hubs j.u) v with
    | none => source
    | some h => Site.atCell j.a (station h)
  gate v := match atPos (hubs j.u) v with
    | none => ⟨source,0,0,0,0⟩
    | some h => j.gate h

theorem tile {s : Site W} (hs : Site.Legal j.a s) :
    j.picture.tile (Site.atCell j.a s) = j.plate s := by
  simp only [picture,j.good.lookup_site j.u hs]

theorem tint {s : Site W} (hs : Site.Legal j.a s) :
    j.picture.tint (Site.atCell j.a s) = j.color s := by
  simp only [picture,j.good.lookup_site j.u hs]

theorem atBase : j.picture.tile source = Blocks.first :=
  j.tile (s:=.base) trivial
theorem dyeBase : j.picture.tint source = rootTint :=
  j.tint (s:=.base) trivial
theorem atNode (v : V W) (s : Bool) : j.picture.tile (j.a.loc (v,s)) = j.node v s :=
  j.tile (s:=.vertex (v,s)) trivial
theorem dyeNode (v : V W) (s : Bool) :
    j.picture.tint (j.a.loc (v,s)) = j.nodeTint v s :=
  j.tint (s:=.vertex (v,s)) trivial
theorem atRelay {e : Link W} {i : Nat} (pi : 0<i) (hi : i<(j.a.edge e).len) :
    j.picture.tile ((j.a.edge e).pos i) = j.relay e i :=
  j.tile (s:=.inner e i) ⟨pi,hi⟩
theorem dyeRelay {e : Link W} {i : Nat} (pi : 0<i) (hi : i<(j.a.edge e).len) :
    j.picture.tint ((j.a.edge e).pos i) = j.relayTint e i :=
  j.tint (s:=.inner e i) ⟨pi,hi⟩

theorem atBox (h : Hub W) :
    j.picture.box (idHub j.u h) = Site.atCell j.a (station h) := by
  simp [picture,idHub,DirectedTRVB.lookup (all_hubs j.u h)]

theorem atGate (h : Hub W) : j.picture.gate (idHub j.u h) = j.gate h := by
  simp [picture,idHub,DirectedTRVB.lookup (all_hubs j.u h)]

theorem siteCases {R : Cell → Prop}
    (empty : ∀ b, j.picture.tile b=Blocks.void → R b)
    (base : R source)
    (point : ∀ v s, R (j.a.loc (v,s)))
    (inner : ∀ e i, 0<i → i<(j.a.edge e).len → R ((j.a.edge e).pos i)) :
    ∀ b, R b := by
  intro b
  cases e : j.a.lookup j.u b with
  | none => exact empty b (by simp [picture,e])
  | some s =>
    obtain ⟨u,rfl⟩ := (j.good.lookup_iff j.u).mp e
    cases s with
    | base => exact base
    | vertex v => exact point v.1 v.2
    | inner a i => exact inner a i u.1 u.2

theorem checked : ∀ b, (j.picture.tile b).ok=true := by
  refine j.siteCases (R:=fun b => (j.picture.tile b).ok=true) ?_ ?_ ?_ ?_
  · intro _ e; rw [e]; exact void_ok
  · dsimp only; rw [j.atBase]; exact first_ok
  · intro v s; rw [j.atNode]; exact j.node_ok _ _
  · intro e i p h; rw [j.atRelay p h]; exact j.relay_ok p h

theorem bounds (b : Cell) (i : Nat) (h : i∈(j.picture.tile b).nums) :
    InRange j.m b := by
  cases eq : j.a.lookup j.u b with
  | none => simp [picture,eq,Blocks.void,Chart.nums] at h
  | some _ => exact j.good.lookup_bound j.u eq

theorem corner : ∀ b, (j.picture.tile b).root=true ↔ b=source := by
  intro b
  refine ⟨?_,fun e => by rw [e,j.atBase]; rfl⟩
  intro m
  cases eq : j.a.lookup j.u b with
  | none => simp [picture,eq,Blocks.void] at m
  | some s =>
    obtain ⟨u,rfl⟩ := (j.good.lookup_iff j.u).mp eq
    rw [j.tile u] at m
    cases s with
    | base => rfl
    | vertex v =>
      obtain ⟨v,b⟩ := v
      cases v <;> cases b <;> contradiction
    | inner e i =>
      cases e <;> simp [plate,relay] at m <;> try contradiction
      split at m <;> contradiction

theorem station_legal (h : Hub W) : Site.Legal j.a (station h) := by
  cases h with
  | arc e => exact ⟨by decide,j.long (.free e)⟩
  | q | p => trivial

theorem local_gate (h : Hub W) : j.gate h∈(j.plate (station h)).gates := by
  cases h with
  | arc => exact List.Mem.head _
  | q => exact List.Mem.head _
  | p => exact List.Mem.tail _ (List.Mem.head _)

theorem all_gates {s : Site W} {h : Fork} (m : h∈(j.plate s).gates) :
    ∃ v, station v=s ∧ j.gate v=h := by
  cases s with
  | base => contradiction
  | vertex v =>
    obtain ⟨v,b⟩ := v
    cases v with
    | none => cases b <;> contradiction
    | some w =>
      change h ∈ [j.gate (.q w b),j.gate (.p w b)] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨.q w b,rfl,rfl⟩
      · exact ⟨.p w b,rfl,rfl⟩
  | inner e i =>
    cases e with
    | rigid => contradiction
    | free e =>
      by_cases a : i=1
      · subst i
        change h ∈ [j.gate (.arc e)] at m
        exact ⟨.arc e,rfl,(show h=j.gate (.arc e) by simpa using m).symm⟩
      · simp [plate,relay,a,thin] at m

theorem splitSites (r : Face) (s : Bool) : (qGate r s).pos≠(pGate r s).pos := by
  cases r <;> cases s <;> decide

theorem site_unique {v w : Hub W} (s : station v=station w)
    (h : (j.gate v).pos=(j.gate w).pos) : v=w := by
  cases v <;> cases w <;> simp [station] at s ⊢
  all_goals first | exact s | skip
  all_goals
    obtain ⟨rfl,rfl⟩ := s
    first | exact (splitSites _ _ h).elim | exact (splitSites _ _ h.symm).elim

theorem sound (h : j.picture.Paired) : j.picture.Sound j.m P Q := by
  refine ⟨j.checked,j.bounds,j.corner,?_,?_,?_,?_,h⟩
  · rw [j.dyeBase]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro _ ⟨v,rfl⟩
    rw [j.atBox,j.atGate,j.tile (j.station_legal v)]
    exact j.local_gate v
  · intro b g m
    cases e : j.a.lookup j.u b with
    | none => simp [picture,e,Blocks.void] at m
    | some s =>
      obtain ⟨hs,rfl⟩ := (j.good.lookup_iff j.u).mp e
      rw [j.tile hs] at m
      obtain ⟨v,rfl,rfl⟩ := j.all_gates m
      exact ⟨idHub j.u v,⟨v,rfl⟩,j.atBox v,j.atGate v⟩
  · rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩ b p
    rw [j.atBox,j.atBox] at b
    rw [j.atGate,j.atGate] at p
    exact congrArg _ (j.site_unique
      (j.good.site_inj (j.station_legal v) (j.station_legal w) b) p)

#print axioms sound
end Tiles.Job

