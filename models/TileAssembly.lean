-- SPDX-License-Identifier: MIT
-- 方片装配总入口。没有整体边、交口几何、桥、纤维几何、Divides 或 Forge.Spec 前提。
import TileLimits
namespace Tiles.Map
open TileCharge Coarse Upper.Forge
variable {a : Map} {m : Int} {r : Grid.Kit} {j n : Nat} {u : Grid.Post}

-- 端点证书仅列两端交口编号及图关联。几何空间来自 Verified.inside。
structure Endpoints (a : Map) (g : Junction.Net) (j v w : Nat) : Prop where
  real : a.real v
  other : a.real w
  distinct : v ≠ w
  first : j∈g.legs v
  second : j∈g.legs w
  only : ∀ x, a.real x → j∈g.legs x → x=v ∨ x=w

structure Dimensions (r : Grid.Kit) (m : Int) (n : Nat) : Prop where
  bias : r.bias≤1
  distinct : Junction.distinct r.ids
  allowance : (r.plan.allowance:Int)+100 ≤ r.size.R
  total : r.ids.length=3*r.t+2
  aligned : r.size.L%4=0
  span : r.size.row (65*m)+16<n

def Posts (a : Map) (r : Grid.Kit) : Prop :=
  ∀ j u, r.post j=some u → j∈r.rest ∧ u.atStep=12*r.size.R+2 ∧
    ∃ v w, a.Endpoints r.g j v w ∧ u.cut=choose (a.drawing r.P) j v w

theorem Laid.marks (l : a.Laid m r) (net : a.Graph r.P r.Q r.g) (slots : a.Posts r)
    (post : r.post j=some u) :
    j∈r.rest ∧ Divides r.drawing j u.cut ∧ u.atStep=12*r.size.R+2 ∧
    0<Physical.across u.cut.axis u.cut.low := by
  obtain ⟨mem,eq,v,w,e,cut⟩ := slots j u post
  have ends : Ends (a.drawing r.P) r.g j v w :=
    ⟨e.real,e.other,e.distinct,e.first,e.second,e.only,l.verified.positive e.real⟩
  have valid := l.verified.valid net
  rw [l.assembled,cut]
  exact ⟨mem,solo_divides valid l.verified.actual ends,eq,solo_positive valid ends⟩

theorem Laid.spec (l : a.Laid m r) (fib : a.Fibers r.P r.Q r.rest)
    (net : a.Graph r.P r.Q r.g) (dims : Dimensions r m n) (slots : a.Posts r) :
    Spec r n := by
  have h := l.verified
  have valid : Valid r.drawing r.P r.Q r.g := by rw [l.assembled]; exact h.valid net
  have actual : Actual r.drawing := by rw [l.assembled]; exact h.actual
  have leg (v) (c : (r.g.legs v).length=4) : r.drawing.real v := by
    rw [l.assembled]; exact (net.degree v).mpr c
  have root : r.drawing.At source elbow r.P := by rw [l.assembled]; exact bent a _
  refine ⟨⟨valid,dims.bias,dims.distinct,dims.allowance⟩,dims.total,dims.aligned,
    h.room dims.span,fun _ _ use => l.inside dims.span use,leg,actual,
    fun _ _ use => l.elbow_only use,root,
    fun t => l.seed (h.root t).2,fun t => l.seed (h.root t).1,
    fun _ mem => l.plain_exists fib mem,?_,?_,?_,fun _ _ p => l.marks net slots p⟩
  · exact fun _ mem _ con start _ use => l.fibers fib mem con start use
  · exact fun _ con start _ use => l.center fib con start use
  · exact fun _ _ con start _ use => l.tails fib con start use

theorem assemble (h : a.Verified m r.P r.Q) (built : r.drawing = a.drawing r.P)
    (fib : a.Fibers r.P r.Q r.rest) (net : a.Graph r.P r.Q r.g)
    (dims : Dimensions r m n) (slots : a.Posts r) : Spec r n :=
  Laid.spec ⟨h,built⟩ fib net dims slots

#print axioms assemble
end Tiles.Map

