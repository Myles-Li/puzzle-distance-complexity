-- SPDX-License-Identifier: MIT
import MDVRigid
import MDWeave
/-!
由给定分段直接得到逐步走法。这里使用可执行的 produce，
只用局部步字的合法性来粘合，各单元仍然可以交错访问。
-/
namespace MDJoin
open MDVisit
namespace Tape
set_option maxHeartbeats 1200000
variable {I : Type} [DecidableEq I] {i j : I} {cs e : Log I}
  {x y z : Cell} {w : Word} {p : Piece} {D : Dock I} {t : Stock}

def cost (k len : Nat) := (2*k+5)*k+len+1

def output (P : Plans I) (cs : Log I) := edges (produce P cs)

def Attested (D : Dock I) (cs : Log I) (paid : Bool) (u : I) (P : Plans I) :=
  ∀ i, Visits (D.part i) (select i cs) (P i) ∧
      (∃ t, Play true (D.init i) (join (P i)) t ∧ Settled t) ∧
      (join (P i)).length=amount (D.init i)+(if u=i then (if paid then 2 else 0) else 0)

theorem render (tr : Trail x (edges cs) y) (free : x∉D.base.map Prod.fst)
    {paid : Bool} {u : I} {P : Plans I} (go : Attested D cs paid u P) :
    Trail x (output P cs) y ∧ (∃ t, Play true D.base (output P cs) t ∧ Settled t) ∧
    (output P cs).length=amount D.base+(if paid then 2 else 0) ∧
    (∀ a b, (a,b)∈output P cs → ∃ i, ends (D.part i) a b) ∧
    (applyAll P [] cs).time≤cost cs.length (output P cs).length := by
  obtain ⟨sp,per⟩ := play P tr (D:=D) (fun i => (go i).1)
  have solved : Dock.each D.init true (produce P cs) := by
    intro i; rw [per]; exact (go i).2.1
  refine ⟨sp.trail.2,D.fuse solved sp.trail.2 D.start
    (fun z m => free (List.mem_map.mpr ⟨_,m,rfl⟩)),?_,sp.scope,?_⟩
  · rw [output,edges,List.length_map,←Dock.counts D (produce P cs),
      Dock.sums_bump D.ids D.clean u (if paid then 2 else 0) (fun i => amount (D.init i)),
      Dock.price_pack,if_pos (D.all u)]
    · rfl
    intro j
    rw [per]; exact (go j).2.2
  rw [output,edges,List.length_map]
  exact bound P cs

theorem peel {write : I → Word → List Word} (law : Compiler D write)
    (path : Trail x w y) (sol : Play false D.base w t) (last : Settled t)
    (start : D.exterior x) (stop : D.exterior y) :
    ∃ l, Trail x (edges l) y ∧
      (∀ i a b, (i,a,b)∈l → a∈(D.part i).ins ∧ b∈(D.part i).outs) ∧
      (∀ i, Legal (D.part i) (select i l)) ∧ w=output (table write l) l := by
  obtain ⟨e,g,good,localOK⟩ := Dock.tag sol D.start (bank:=D.init) rfl
    (fun i => straight.base (D.part i)) last
  subst w
  obtain ⟨l,sp⟩ := Dock.cut_at_outputs good path start stop
  refine ⟨l,sp.trail.1,sp.ports,?_,by rw [output,recover law sp localOK]⟩
  intro i
  obtain ⟨parts,v,eq⟩ := sp.summary i
  refine ⟨parts,v,v.shape,?_⟩
  rw [←eq]
  exact localOK i

#print axioms render
#print axioms peel

end Tape
end MDJoin
