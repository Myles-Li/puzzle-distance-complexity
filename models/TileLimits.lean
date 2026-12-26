-- SPDX-License-Identifier: MIT
-- 片号有界便足以推出全部正向 Segment 端点界。肘点无入边。
import TileGlue
namespace Tiles.Map
open TileCharge Coarse Upper.Forge
variable {a : Map} {m : Int} {r : Grid.Kit} {P j n : Nat} {Q : Bool → Nat}
  {x y : Cell} {e : Segment}

theorem Verified.point (h : a.Verified m P Q) (v : a.Plain x y j) :
    InRange (65*m) x := by
  obtain ⟨b,i,p,w,rfl,_⟩ := v
  obtain ⟨u,s⟩ := h.limits w
  unfold InRange at u
  unfold Local at s
  simp only [origin,InRange]; omega

theorem Verified.nonempty (h : a.Verified m P Q) : 0<m := by
  obtain ⟨i,t,_⟩ := (h.root false).1
  have s := (h.shape _ _ _ _ t).1
  simp only [InRange,source] at s; omega

theorem Verified.room (h : a.Verified m P Q) {s : Grid.Scale}
    (b : s.row (65*m)+16<n) : 2*s.L+32<n := by
  have positive := h.nonempty
  have l := s.step (show 2<65*m by omega)
  have t := s.thick
  have w := s.wide
  have e : s.row 2=2*s.L := Int.mul_comm _ _
  rw [e] at l
  omega

theorem Laid.inside (l : a.Laid m r) (b : r.size.row (65*m)+16<n)
    (use : e.Used r j) :
    0 ≤ e.low.1 ∧ 0 ≤ e.low.2 ∧
    r.size.row e.high.1 + 16 < n ∧ r.size.row e.high.2 + 16 < n := by
  have h := l.verified
  have v := l.plain use
  have x := h.point v
  have y := h.point (h.plain_symm v)
  have c := r.size.step y.2.2.2
  have d := r.size.step y.2.1
  have p := r.size.positive
  exact ⟨x.1,x.2.2.1,by omega,by omega⟩

theorem Laid.elbow_only (l : a.Laid m r) (use : e.Used r j) (atTurn : e.At elbow) :
    j=r.P ∧ e.low=elbow := by
  have v := l.plain use
  rcases atTurn with lo|hi
  · rw [← lo] at v
    exact ⟨(l.verified.elbow_tip v).2,lo.symm⟩
  have u := l.verified.plain_symm v
  rw [← hi] at u
  have t := rising e
  rw [← hi] at t
  rcases (l.verified.elbow_tip u).1 with k|k <;> rw [k] at t <;>
    simp only [eastOf,southOf,elbow] at t <;> omega

#print axioms Laid.inside
#print axioms Laid.elbow_only
end Tiles.Map

