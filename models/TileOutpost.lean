-- SPDX-License-Identifier: MIT
-- 远端顶点上的一个四臂交口必有一根普通管。取其在交口旁的第一条单位边。
import TileSouth
namespace TileNet.Distant
open TileCharge DirectedTRVB RibbonLayout Coarse Upper.Forge
variable {W : Type} [DecidableEq W] {d : Digraph W} {a : RibbonLayout.Drawing W} {s : Int}

theorem doubled (e : Enum W) (h : a.Valid d s) (o : a.RootOrder)
    (w : W) (sum : let p := a.loc (some w,true); p.1+p.2+70=s) :
    let b := Tiles.Job.layout e h o
    ∃ v, b.real v ∧ let p := (b.fork v).pos; 130*(s-70)+2≤p.1+p.2 := by
  let j := Tiles.Job.prepare e h o
  let H : Hub W := .q w true
  let v := idHub e H
  let b := Tiles.Job.layout e h o
  obtain ⟨layout,ok,_⟩ := job_correct e h o
  have real : b.real v := layout.live H
  have box : b.box v=twice (a.loc (some w,true)) := j.atBox H
  have inner := (ok.inside _ real).2.1
  change Tiles.Indoor (b.hub v).pos at inner
  refine ⟨v,real,?_⟩
  change 130*(s-70)+2≤(b.fork v).pos.1+(b.fork v).pos.2
  simp only [Tiles.Map.fork,Tiles.origin,box,twice]
  unfold Tiles.Indoor at inner
  omega

variable {r : Grid.Kit} {n v : Nat}

theorem ordinary (h : Spec r n) (names : Named r) (real : r.drawing.real v) :
    ∃ j, j ∈ (r.drawing.fork v).ids ∧ j ∈ r.rest := by
  apply Classical.byContradiction
  intro bad
  have small : Junction.within (r.drawing.fork v).ids [r.P,r.Q false,r.Q true] := by
    intro j hit
    have t := names v real j ((h.drawing.list _ real _).mpr hit)
    simp only [Grid.Kit.ids,List.mem_cons] at t
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact t.imp_right (fun h => h.imp_right (fun e => e.resolve_right (fun p => bad ⟨j,hit,p⟩)))
  have no := Tiles.Map.length_of_within (h.drawing.ids _ real) small
  exact (by decide : ¬(4≤3)) no

theorem arm {j : Nat} (h : Spec r n) (real : r.drawing.real v)
    (hit : j ∈ (r.drawing.fork v).ids) :
    let p := (r.drawing.fork v).pos
    ∃ e : Segment, e.Used r j ∧ p.1+p.2≤e.low.1+e.low.2+1 := by
  let t := r.drawing.fork v
  let p := t.pos
  have use : ∀ q, t.pin q j → r.drawing.At p q j := fun q => h.actual _ real q j
  change j∈t.ids at hit
  simp only [Fork.ids,List.mem_cons,List.not_mem_nil,or_false] at hit
  change ∃ e : Segment, e.Used r j ∧ p.1+p.2≤e.low.1+e.low.2+1
  rcases hit with w|e|m|s
  · refine ⟨⟨westOf p,false⟩,?_,by simp [westOf]; omega⟩
    have eq : (Segment.mk (westOf p) false).high=p := by simp [Segment.high,Grid.ahead,westOf,eastOf]
    rw [Segment.Used,eq]
    exact Or.symm (use _ (.inl ⟨rfl,w⟩))
  · exact ⟨⟨p,false⟩,use _ (.inr (.inl ⟨rfl,e⟩)),by simp; omega⟩
  · refine ⟨⟨northOf p,true⟩,?_,by simp [northOf]; omega⟩
    have eq : (Segment.mk (northOf p) true).high=p := by simp [Segment.high,Grid.ahead,northOf,southOf]
    rw [Segment.Used,eq]
    exact Or.symm (use _ (.inr (.inr (.inl ⟨rfl,m⟩))))
  exact ⟨⟨p,true⟩,use _ (.inr (.inr (.inr ⟨rfl,s⟩))),by simp; omega⟩

#print axioms doubled
#print axioms ordinary
#print axioms arm
end TileNet.Distant


