-- SPDX-License-Identifier: MIT
-- 邻接保持映射可以压缩若干边。若给出两对互不相交的重合见证，像的列表长度可少二。
import TileGap
namespace TileNet.Plateau
open TileCharge
variable {s t : List Cell} {f : Cell → Cell}

def Short (s : List Cell) (f : Cell → Cell) :=
  ∀ p, p∈s → ∀ q, q∈s → Adj p q → f p=f q ∨ Adj (f p) (f q)

theorem transport (h : Junction.Connected s) (short : Short s f)
    (co : ∀ p, p∈s → f p∈t) (onto : ∀ q, q∈t → ∃ p, p∈s ∧ f p=q) :
    Junction.Connected t := by
  obtain ⟨p,hp⟩ := h.1
  refine ⟨⟨_,co _ hp⟩,?_⟩
  rintro u ⟨a,ha,yes⟩ step q hq
  obtain ⟨x,hx,rfl⟩ := onto _ ha
  obtain ⟨y,hy,rfl⟩ := onto _ hq
  refine h.2 (fun i => u (f i)) ⟨x,hx,yes⟩ ?_ y hy
  intro a ha ga b hb edge
  rcases short a ha b hb edge with eq|move
  · exact eq ▸ ga
  exact step _ (co _ ha) ga _ (co _ hb) move

theorem forget_one (p : Cell) (hp : p∈s) :
    ∃ r : List Cell, r.length+1=s.length ∧ ∀ q, q∈s ↔ q=p ∨ q∈r := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    rcases List.mem_cons.mp hp with eq|hit
    · subst x
      exact ⟨s,rfl,fun _ => List.mem_cons⟩
    obtain ⟨r,c,m⟩ := ih hit
    refine ⟨x::r,by simp only [List.length_cons]; omega,?_⟩
    intro q
    simp only [List.mem_cons,m q,or_left_comm]

theorem shrink (h : Junction.Connected s) (short : Short s f)
    {p q u v : Cell} (a : p∈s) (b : q∈s) (c : u∈s) (d : v∈s)
    (pq : p≠q) (up : u≠p) (uq : u≠q) (vp : v≠p) (vq : v≠q)
    (pu : f p=f u) (qv : f q=f v) :
    ∃ r, Junction.Connected r ∧ r.length+2=s.length ∧ ∀ x, x∈s → f x∈r := by
  obtain ⟨l,lc,le⟩ := forget_one _ a
  obtain ⟨t,tc,te⟩ := forget_one _ ((le q).mp b |>.resolve_left (Ne.symm pq))
  have ok (x : Cell) (hx : x∈s) (p' : x≠p) (q' : x≠q) : x∈t :=
    ((te x).mp (((le x).mp hx).resolve_left p')).resolve_left q'
  have inside : ∀ x, x∈s → f x∈t.map f := by
    intro x hx
    by_cases eq : x=p
    · subst x
      exact List.mem_map.mpr ⟨u,ok _ c up uq,pu.symm⟩
    by_cases eq' : x=q
    · subst x
      exact List.mem_map.mpr ⟨v,ok _ d vp vq,qv.symm⟩
    exact List.mem_map.mpr ⟨x,ok _ hx eq eq',rfl⟩
  refine ⟨_,transport h short inside ?_,by rw [List.length_map]; omega,inside⟩
  intro y hy
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hy
  exact ⟨x,(le x).mpr (.inr ((te x).mpr (.inr hx))),eq⟩

#print axioms transport
#print axioms shrink
end TileNet.Plateau


