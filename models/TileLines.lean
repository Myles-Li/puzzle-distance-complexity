-- SPDX-License-Identifier: MIT
-- 将无向的局部边转成 Forge 中沿正向记录的 Segment，兼容交换端点与闭包传播。
import TileFork
namespace Tiles.Map
open TileCharge Coarse Upper.Forge

def Pair (e : Segment) (x y : Cell) :=
  (e.low=x ∧ e.high=y) ∨ (e.low=y ∧ e.high=x)

variable {r : Grid.Kit} {j : Nat} {e f : Segment}
  {p q x y z : Cell} {F : Segment → Prop}

theorem step (e : Segment) : Adj e.low e.high := by
  cases e with
  | mk l t => cases t <;> simp [Segment.high,Grid.ahead,southOf,eastOf,Adj]

theorem rising (e : Segment) : e.low.1+e.low.2+1=e.high.1+e.high.2 := by
  cases e with
  | mk l t => cases t <;> simp [Segment.high,Grid.ahead,southOf,eastOf] <;> omega

theorem Pair.swap (h : Pair e p q) : Pair e q p := Or.symm h

theorem Pair.first (h : Pair e p q) : e.At p :=
  h.elim (fun t => Or.inl t.1.symm) (fun t => Or.inr t.2.symm)

theorem Pair.unique (u : Pair e p q) (v : Pair f p q) : e=f := by
  have a := rising e
  have b := rising f
  rcases u with ⟨u,w⟩|⟨u,w⟩ <;> rcases v with ⟨v,z⟩|⟨v,z⟩
  · exact Segment.same (u.trans v.symm) (w.trans z.symm)
  · rw [u,w] at a; rw [v,z] at b; omega
  · rw [u,w] at a; rw [v,z] at b; omega
  · exact Segment.same (u.trans v.symm) (w.trans z.symm)

theorem Pair.used (h : Pair e p q) (atEdge : r.drawing.At p q j) : e.Used r j := by
  unfold Segment.Used
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact atEdge
  · exact Or.symm atEdge

theorem make_pair (adj : Adj p q) : ∃ e, Pair e p q := by
  rcases adj with ⟨x,y|y⟩|⟨y,x|x⟩
  · exact ⟨⟨p,true⟩,Or.inl ⟨rfl,Prod.ext x y⟩⟩
  · exact ⟨⟨q,true⟩,Or.inr ⟨rfl,Prod.ext x.symm y.symm⟩⟩
  · exact ⟨⟨p,false⟩,Or.inl ⟨rfl,Prod.ext x y⟩⟩
  · exact ⟨⟨q,false⟩,Or.inr ⟨rfl,Prod.ext x.symm y.symm⟩⟩

def Chosen (r : Grid.Kit) (j : Nat) (F : Segment → Prop) (p q : Cell) :=
  ∃ e, Pair e p q ∧ e.Used r j ∧ F e

theorem Chosen.swap (h : Chosen r j F p q) : Chosen r j F q p := by
  obtain ⟨e,d,u,a⟩ := h
  exact ⟨e,d.swap,u,a⟩

theorem Chosen.of_used (u : e.Used r j) (h : F e) :
    Chosen r j F e.low e.high := ⟨e,Or.inl ⟨rfl,rfl⟩,u,h⟩

theorem Chosen.read (h : Chosen r j F e.low e.high) : F e := by
  obtain ⟨f,b,_,g⟩ := h
  have eq : f=e := b.unique (Or.inl ⟨rfl,rfl⟩)
  exact eq ▸ g

theorem Chosen.pass (h : Chosen r j F x y) (cont : Connected r j F)
    (free : Through r.drawing x) (adj : Adj x z) (atEdge : r.drawing.At x z j) :
    Chosen r j F x z := by
  obtain ⟨e,u,old,first⟩ := h
  obtain ⟨f,v⟩ := make_pair adj
  have new : f.Used r j := v.used atEdge
  exact ⟨f,v,new,cont e old first f new ⟨x,u.first,v.first,free⟩⟩

structure Laid (a : Map) (m : Int) (r : Grid.Kit) : Prop where
  verified : a.Verified m r.P r.Q
  assembled : r.drawing=a.drawing r.P

variable {a : Map} {m : Int} {b : Cell} {u : Port} {i : Nat}

theorem Laid.plain (l : a.Laid m r) (use : e.Used r j) : a.Plain e.low e.high j := by
  unfold Segment.Used at use
  rw [l.assembled] at use
  exact l.verified.unit_plain use (step e)

theorem Laid.inner (l : a.Laid m r) (t : a.Touch b i p q) (name : a.label b i=j) :
    r.drawing.At (origin b p) (origin b q) j := by
  rw [l.assembled]; exact translated t name

theorem Laid.bridge (l : a.Laid m r) (t : a.lead b u=some i) (name : a.label b i=j) :
    r.drawing.At (origin b u.foot) (origin (u.neighbor b) u.flip.foot) j := by
  rw [l.assembled]; exact bridged t name

theorem Laid.step_local (l : a.Laid m r) (t : a.Touch b i p q) :
    Adj (origin b p) (origin b q) :=
  origin_adj _ (l.verified.shape _ _ _ _ t).2.2

theorem Laid.free_local (l : a.Laid m r) (t : a.Touch b i p q) (s : a.Free b p) :
    Through r.drawing (origin b p) := by
  rw [l.assembled]; exact l.verified.free (l.verified.shape _ _ _ _ t).2.1 s

theorem Laid.free_contact (l : a.Laid m r) (b : Cell) (u : Port) :
    Through r.drawing (origin b u.foot) := by
  rw [l.assembled]; exact l.verified.port_free b u

theorem Laid.witness (l : a.Laid m r) (t : a.Used b i) (name : a.label b i=j) :
    ∃ e : Segment, e.Used r j := by
  obtain ⟨p,q,u⟩ := t
  obtain ⟨e,v⟩ := make_pair (l.step_local u)
  exact ⟨e,v.used (l.inner u name)⟩

theorem Laid.ray (l : a.Laid m r) {t : Bool} (d : a.Ray p t i) (name : a.label source i=j) :
    (Segment.mk p t).Used r j := by
  have hit := l.inner d name
  rw [zero_move,zero_move] at hit
  exact hit

theorem Laid.seed (l : a.Laid m r) {t : Bool} (d : a.Seed p t j) :
    (Segment.mk p t).Used r j := by
  obtain ⟨i,x,e⟩ := d
  exact l.ray x e

#print axioms Chosen.pass
#print axioms Laid.plain
end Tiles.Map

