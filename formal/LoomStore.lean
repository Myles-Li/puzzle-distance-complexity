-- SPDX-License-Identifier: MIT
import LoomZone

/-!
第一轮的实际路径。回第一列后，任一行带均可在不改变本带的情形下继续处理。
-/
open Belt ClearRows Parking OptimalSearch
namespace Loom
variable {T : Type} {d : Data T} {r q t : Nat}
    {a : Int} {x y : Box T}

def held (d : Data T) (a : Int) (p : Pick r) (t : Nat) (x : Box T) : Box T :=
  (fun i => checkpoint a d.L d.R p t (x.1 i),(a,d.L+2*t))

def packed (d : Data T) (a : Int) (p : Pick r) (t : Nat) (x : Box T) : Box T :=
  (fun i => seal a d.L d.R p t (x.1 i),(a,1))

theorem load (z : Scale d.L d.R r) (g : Range d a q) (p : Pick r)
    (ok : Solid d.n x) (blank : x.2=(a,1)) (rdy : Ready d a d.L d.R x) :
    PathCost d x (held d a p r x) (r*r) (2*d.n+r*16) ∧
    Ready d a (d.L+2*r) (d.R-2*r) (held d a p r x) := by
  have start := entry_paid g ok blank
  have move : (d.L+2*((0:Nat):Int))=d.L := by omega
  have room : (d.R-2*((0:Nat):Int))=d.R := by omega
  obtain ⟨y,c,b,h,f⟩ := run_to z g.legal p (fun i => Belt.push a 1 1 d.L (x.1 i))
    start.solid (t:=0) (by rw [move]; rfl)
    (by rw [move,room]; exact entry_ready rdy)
    (by intro i; rw [sim_zero]; rfl) r (by omega)
  rw [Nat.zero_add] at b h f
  have eq : y=held d a p r x := Prod.ext (funext h) b
  subst y
  exact ⟨(to_path start).add c (by omega) (by omega),f⟩

theorem reenter (z : Scale d.L d.R r) (g : Range d a q) (h : t≤31*r)
    (ok : Solid d.n y) (blank : y.2=(a,1)) :
    PathCost d y (across y a 1 1 (d.L+2*t)) 0 (2*d.n) := by
  have := z.wide
  have := g.start
  exact to_path (bridge ok blank (.inl ⟨rfl,by omega⟩)
    (g.legal.cell (by omega) (by omega)))

theorem retreat (g : Range d a q) (ok : Solid d.n y) (blank : y.2=(a,d.L+2*t)) :
    PathCost d y (across y a (-1) (d.L+2*t) 1) 0 (2*d.n) := by
  have := g.start
  have := g.rows
  have := g.last
  exact to_path (bridge ok blank (.inr ⟨rfl,by omega⟩) (by unfold InBoard; simp only; omega))

theorem outward (z : Scale d.L d.R r) (g : Range d a q) (p : Pick r)
    (ok : Solid d.n x) (blank : x.2=(a,1)) (rdy : Ready d a d.L d.R x) :
    PathCost d x (packed d a p r x) (r*r) (8*d.n) := by
  obtain ⟨u,_⟩ := load z g p ok blank rdy
  have ret := retreat (t:=r) g u.last rfl
  have same : across (held d a p r x) a (-1) (d.L+2*r) 1=packed d a p r x := by
    refine Prod.ext (funext ?_) rfl
    intro i
    change Belt.push _ _ _ _ (checkpoint _ _ _ _ _ _) = seal _ _ _ _ _ _
    by_cases region : Zone a (x.1 i)
    · rw [seal,if_pos region]
    have ne : x.1 i≠(a,1) := blank ▸ ok.1.apart i
    rw [unlocked z g.start p region ne (by omega), seal_off _ _ _ _ _ _ region]
    exact (passthrough region ne _).2
  rw [same] at ret
  have := z.wide
  have := g.endp
  have := g.start
  exact u.add ret (by omega) (by omega)

def resume (a L : Int) (x y : Box T) (i : T) :=
  if Zone a (x.1 i) then Belt.push a 1 1 L (x.1 i) else y.1 i

theorem resume_eq (z : Scale d.L d.R r) (g : Range d a q) (p : Pick r)
    (ok : Solid d.n x) (blank : x.2=(a,1)) (rdy : Ready d a d.L d.R x)
    (oy : Solid d.n y) (by' : y.2=(a,1))
    (agree : ∀ i, Zone a (x.1 i) → y.1 i=seal a d.L d.R p r (x.1 i))
    (away : ∀ i, ¬Zone a (x.1 i) → ¬Zone a (y.1 i)) :
    let b := across y a 1 1 (d.L+2*r)
    (∀ i, b.1 i=sim a d.L d.R p r (resume a d.L x y i)) ∧
    Ready d a (d.L+2*r) (d.R-2*r) b := by
  obtain ⟨u,f⟩ := load z g p ok blank rdy
  have actions (i : T) :
      Belt.push a 1 1 (d.L+2*r) (y.1 i) = sim a d.L d.R p r (resume a d.L x y i) := by
    unfold resume
    split
    · rename_i h
      rw [agree i h,seal,if_pos h]
      exact uncross a _ (u.last.1.apart i)
    · rename_i h
      have ne : y.1 i≠(a,1) := by' ▸ oy.1.apart i
      rw [(passthrough (away i h) ne _).1,z.still p g.start (away i h) (by omega)]
  refine ⟨actions,?_⟩
  intro i
  change Belt.Good _ _ _ _ _ (Belt.push a 1 1 (d.L+2*r) (y.1 i))
  rw [actions,resume]
  split
  · exact f i
  · rename_i h
    have outer := away i h
    rw [z.still p g.start outer (by omega)]
    have := g.start
    unfold Zone at outer
    unfold Belt.Good
    omega

theorem finish_load (z : Scale d.L d.R r) (g : Range d a q) (p p₀ : Pick r)
    (ok : Solid d.n x) (blank : x.2=(a,1)) (rdy : Ready d a d.L d.R x)
    (oy : Solid d.n y) (by' : y.2=(a,1))
    (agree : ∀ i, Zone a (x.1 i) → y.1 i=seal a d.L d.R p r (x.1 i))
    (away : ∀ i, ¬Zone a (x.1 i) → ¬Zone a (y.1 i)) :
    ∃ v, PathCost d y v 0 (8*d.n) ∧ v.2=(a,1) ∧
      ∀ i, v.1 i=if Zone a (x.1 i) then seal a d.L d.R p₀ (31*r) (x.1 i) else y.1 i := by
  obtain ⟨b,f⟩ := resume_eq z g p ok blank rdy oy by' agree away
  have initial := reenter z g (t:=r) (by omega) oy by'
  obtain ⟨w,s,m,e,_⟩ := run_to z g.legal p (resume a d.L x y)
    initial.last rfl f b (30*r) (by omega)
  rw [show r+30*r=31*r by omega] at m e
  have last := retreat g s.last m
  refine ⟨_,(initial.add s (h:=0) (e:=2*d.n+30*r*16) (Nat.zero_le _) (by omega)).add last
    (by omega) (by have := z.wide; have := g.endp; have := g.start; omega),rfl,?_⟩
  intro i
  change Belt.push a (-1) _ 1 (w.1 i)=_
  rw [e i,resume]
  by_cases region : Zone a (x.1 i)
  · rw [if_pos region,if_pos region,seal,if_pos region,checkpoint,sim_close z a p p₀]
  · have ne : y.1 i≠(a,1) := by' ▸ oy.1.apart i
    rw [if_neg region,if_neg region,z.still p g.start (away i region) (by omega)]
    exact (passthrough (away i region) ne _).2

#print axioms finish_load
end Loom

