-- SPDX-License-Identifier: MIT
-- 给网格层的逐点端口表。每个名字 z 对应匹配线 B(z)→A(z)。
-- send (z,i)=(w,j) 表示 A(z) 的 i 号可选出端接 B(w) 的 j 号可选入端。
import RibbonCircuit
import PipeEndpoints

namespace Ribbon
open Marked ArcNet ArcNet.Wire ArcNet.Wire.Site DirectedTRVB

variable {A : Type}

-- 端口的顶点按原可选弧方向读为 A₀ B₁ A₂ B₃ A₄ B₅。
-- entry 与 leave 含有原弧两端的实际槽号，inner 的四点依次为 B₁、A₂、B₃、A₄。
structure Cap (g : Network A) (entry leave : Arc A) (s : Bool)
    (B₁ A₂ B₃ A₄ : A) : Prop where
  beginAt : g.send entry = (B₁,s)
  back : g.send (A₂,!s) = (B₁,!s)
  middle : g.send (A₂,s) = (B₃,s)
  other : g.send (A₄,!s) = (B₃,!s)
  endAt : g.send (A₄,s) = leave

theorem north [DecidableEq A] (g : Network A) (p : Pair A) :
    Cap (add g p) (prior p.a) (prior (g.send p.a)) true bot low high Site.top := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change send g p (prior p.a) = _
  rw [send_prior,if_pos rfl]

theorem south [DecidableEq A] (g : Network A) (p : Pair A) :
    Cap (add g p) (prior p.b) (prior (g.send p.b)) false Site.top high low bot := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change send g p (prior p.b) = _
  rw [send_prior,if_neg (Ne.symm p.ne),if_pos rfl]

-- 一根四线带延长一列时，每行都得到 A′、B′ 两处断点。
-- A′ 的 true 支路在东翼，false 支路在西翼。B′ 的入端编号与之相同。
def upstream (r : Fork.Row) : Site (Site A) := Fork.flipRow (old (Fork.site r))
def downstream (r : Fork.Row) : Site (Site A) := Fork.slot (Fork.site r)

theorem double (f : Network (Site A)) (r : Fork.Row) (i : Bool) :
    (Fork.column f).send (upstream r,i) = (downstream r,i) := by
  change (Fork.column f).send (Fork.alternate.edge (Fork.branch r i)) = _
  simp only [Fork.column,Iso.relabel,Iso.leftEdge]
  change Fork.alternate.edge (Fork.send f (Fork.branch r i)) = _
  rw [Fork.aux_send]
  rfl

theorem source_half (f : Network (Site A)) (x : Arc (Site A))
    (r : Fork.Row) (i : Bool) (eq : f.send x = (Fork.site r,i)) :
    (Fork.column f).send (mapArc Fork.slot x) = (upstream r,i) := by
  change (Fork.column f).send (Fork.alternate.edge (Fork.image x)) = _
  simp only [Fork.column,Iso.relabel,Iso.leftEdge]
  change Fork.alternate.edge (Fork.send f (Fork.image x)) = _
  rw [Fork.main_send,eq]
  rfl

theorem target_half (f : Network (Site A)) (r : Fork.Row) (i : Bool) :
    (Fork.column f).send (downstream r,i) =
      Fork.alternate.edge (prior (f.send (Fork.site r,i))) := by
  change (Fork.column f).send (Fork.alternate.edge (Fork.image (Fork.site r,i))) = _
  simp only [Fork.column,Iso.relabel,Iso.leftEdge]
  change Fork.alternate.edge (Fork.send f (Fork.image (Fork.site r,i))) = _
  rw [Fork.main_send]

-- 0、2 行从下向上，下一列须插在已有双支路的上游。1、3 行恰好相反。
theorem cursor : ((upstream .r0 : Site (Site A)) = Site.top) ∧
    ((downstream .r1 : Site (Site A)) = high) ∧
    ((upstream .r2 : Site (Site A)) = low) ∧
    ((downstream .r3 : Site (Site A)) = bot) := ⟨rfl,rfl,rfl,rfl⟩

-- 五段连接顺序按图面由东向西枚举。每段的两个端口按实际有向弧编号。
def bare (p : Pair A) := (p.a,p.b)

open ArcNet.Fork.Row in
theorem five (p : Pair (Site A)) :
    (Fork.vertical p []).map bare =
      [(mapArc Fork.slot p.a,(upstream r0,true)),
       ((upstream r0,false),(upstream r1,true)),
       ((upstream r1,false),(upstream r2,true)),
       ((upstream r2,false),(upstream r3,true)),
       ((upstream r3,false),mapArc Fork.slot p.b)] := rfl

-- 对接未收缩三次图的左右端名，指明两个可选槽和强制弧。
theorem free_edge {W : Type} (g : Network (Option W)) (e : Edge W) :
    Cubic.src (.free e) = (e.1,true) ∧
    Cubic.dst (ArcNet.direct g) (.free e) = ((g.send e).1,false) ∧
    (ArcNet.direct g).slot e = (g.send e).2 := ⟨rfl,rfl,rfl⟩

theorem rigid_edge {W : Type} (g : Network (Option W)) (v : Option W) :
    Cubic.src (.rigid v) = (v,false) ∧
    Cubic.dst (ArcNet.direct g) (.rigid v) = (v,true) := ⟨rfl,rfl⟩

-- 进入已指定的有向源端或宿端，直接读取所接的 m 交口。
theorem at_A {W : Type} (g : Network (Option W)) (v : Option W) (i : Bool) :
    port (ArcNet.direct g) v true i = (v,i) := rfl
theorem at_B {W : Type} (g : Network (Option W)) (v : Option W) (i : Bool) :
    port (ArcNet.direct g) v false i = g.recv (v,i) := rfl

#print axioms north
#print axioms south
#print axioms double
#print axioms five
end Ribbon

