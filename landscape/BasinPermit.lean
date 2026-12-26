/-
SPDX-License-Identifier: MIT
把真实 Walk 转成 SlideCore.Run，用已经验证的符号不变量排除唯一一次换位。
-/
import BasinTheorem
import SlideParity
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1150000
variable {n k : Nat} {x y z t : Normal n} {a b : XY} {A : SlideCore.Board}

abbrev raw := OptimalSearch.Sliding.Hard.cell

theorem raw_inside (h : InBoard n a) : SlideCore.inside n (raw a) := by
  have w := cell_ok h
  simpa [SlideCore.inside,SlideCore.within] using w

theorem raw_adj (ha : InBoard n a) (hb : InBoard n b) (e : Adj a b) :
    SlideCore.dist (raw a) (raw b)=1 := by
  have ah := pos_cell ha
  have bh := pos_cell hb
  change pos (raw a)=a at ah
  change pos (raw b)=b at bh
  rw [←ah,←bh] at e
  simp only [Adj,pos] at e
  unfold SlideCore.dist
  omega

theorem raw_edge (e : RealEdge n x y) (i : Number n) :
    SlideCore.exchange (raw x.2) (raw y.2) (raw (y.1 i))=raw (x.1 i) := by
  rw [e.2.2.2.1,scatter]
  split
  · rename_i h
    rw [h]
    simp [SlideCore.exchange]
  rename_i no
  have a := cell_ne (e.1.labeled i) e.1.blank (e.1.apart i)
  have b := cell_ne (e.1.labeled i) e.2.1 no
  simp [raw,SlideCore.exchange,a,b]

theorem encode_walk (p : Walk (RealEdge n) x k y) (ok : Filled n x)
    (closed : SlideCore.Finishing.Closed n A) :
    ∃ B, SlideCore.Run n A B (raw x.2) (raw y.2) k ∧ SlideCore.Finishing.Closed n B ∧
      (∀ i, B (raw (y.1 i))=A (raw (x.1 i))) ∧ B (raw y.2)=A (raw x.2) := by
  induction p with
  | root => exact ⟨A,.stop (raw_inside ok.1.blank),closed,fun _ => rfl,rfl⟩
  | @snoc k w y _ e ih =>
    obtain ⟨B,walk,good,all,blank⟩ := ih
    have pre := raw_inside e.1.blank
    have post := raw_inside e.2.1
    have adj := raw_adj e.1.blank e.2.1 e.2.2.1
    have last : SlideCore.Run n B (SlideCore.swap (raw w.2) (raw y.2) B)
        (raw w.2) (raw y.2) 1 := .step pre post adj (.stop post)
    refine ⟨_,walk.trans last,good.swap pre post,?_,?_⟩
    · intro i
      rw [SlideCore.swap,raw_edge e,all]
    rw [SlideCore.Lane.sw_right,blank]


theorem all_marked (ok : Filled n t) (closed : SlideCore.Finishing.Closed n A)
    (marked : ∀ i, A (raw (t.1 i))=raw (t.1 i)) (blank : A (raw t.2)=raw t.2) : A=id := by
  funext u
  by_cases done : A u=u
  · exact done
  have inside := closed _ done
  have h : A (raw (pos u))=raw (pos u) := by
    by_cases empty : pos u=t.2
    · rw [empty]
      exact blank
    obtain ⟨i,eq⟩ := ok.2 _ (pos_ok inside) empty
    rw [←eq,marked]
  rw [raw,cell_pos] at h
  exact h

theorem single_impossible (ox : Filled n x) (ot : Filled n t) (walk : Walk (RealEdge n) x k t)
    (same : x.2=t.2) (ha : InBoard n a) (hb : InBoard n b) (ne : a≠b)
    (final : image (swap a b) x=t) : False := by
  have temp : SlideCore.Finishing.Closed n id := fun _ h => False.elim (h rfl)
  obtain ⟨B,path,closed,tiles,blank⟩ :=
    encode_walk walk ox (temp.swap (raw_inside ha) (raw_inside hb))
  have target (v : XY) (h : InBoard n v) :
      SlideCore.swap (raw a) (raw b) id (raw v)=raw (swap a b v) := (cell_swap ha hb h).symm
  have done : B=id := by
    apply all_marked ot closed
    · intro i
      rw [tiles,target _ (ox.1.labeled i),←final]
      rfl
    rw [blank,target _ ox.1.blank,←final]
    rfl
  rw [done,same] at path
  exact SlideCore.Finishing.no_single (raw_inside ha) (raw_inside hb) (cell_ne ha hb ne) path

#print axioms single_impossible
end Geo.Basin
