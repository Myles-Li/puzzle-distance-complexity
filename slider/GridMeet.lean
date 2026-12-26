-- SPDX-License-Identifier: MIT
import GridLength

/-!
异边近点必有共同端点，且两点均落在其 4R 邻域内。
不能仅检查平行边，还要排除正交边、对角阶梯折返臂与普通边的意外靠近。
-/
namespace Grid.Scale
open TileCharge Coarse
variable {b : Scale} {p q a c x y : Cell}

theorem horizontal_deep (r : b.Range p.1 x.1) (l : b.Line p.2 x.2)
    (h : ¬ b.Close p x (3*b.R)) (g : ¬ b.Close (eastOf p) x (3*b.R)) :
    b.Deep p.1 x.1 := by
  unfold Range at r
  unfold Line at l
  unfold Close at h g
  simp only [eastOf,row_next] at g
  have := b.thick
  unfold Deep
  omega

theorem vertical_deep (l : b.Line p.1 x.1) (r : b.Range p.2 x.2)
    (h : ¬ b.Close p x (3*b.R)) (g : ¬ b.Close (southOf p) x (3*b.R)) :
    b.Deep p.2 x.2 := by
  unfold Range at r
  unfold Line at l
  unfold Close at h g
  simp only [southOf,row_next] at g
  have := b.thick
  unfold Deep
  omega

theorem diagonal_deep (rx : b.Range 0 x.1) (ry : b.Range 0 x.2)
    (lo : x.1 ≤ x.2+23) (hi : x.2 ≤ x.1+23)
    (h : ¬ b.Close source x (3*b.R)) (g : ¬ b.Close elbow x (3*b.R)) :
    b.Deep 0 x.1 ∧ b.Deep 0 x.2 := by
  simp [Range,Close,source,elbow,row_zero,row_one] at rx ry h g
  have := b.thick
  simp only [Deep,row_zero]
  omega

theorem Fits.exclusive (hx : b.Fits p q x) (hy : b.Fits a c y)
    (nx : ¬ b.Close p x (3*b.R)) (nq : ¬ b.Close q x (3*b.R))
    (short : (MD x y : Int) ≤ b.R) : p = a ∧ q = c := by
  have left : y.1 ≤ x.1 + b.R ∧ x.1 ≤ y.1 + b.R ∧
      y.2 ≤ x.2 + b.R ∧ x.2 ≤ y.2 + b.R := by unfold MD at short; omega
  unfold MD at short
  rcases hx with ⟨eq,rx,ry⟩ | ⟨eq,rx,ry⟩ | ⟨ep,eq,rx,ry,lo,hi⟩
  · subst q
    have deep := horizontal_deep rx ry nx nq
    rcases hy with ⟨ec,sx,sy⟩ | ⟨_,sx,_⟩ | ⟨_,_,_,_,_,_⟩
    · have same := Prod.ext (deep.interior sx left.1 left.2.1)
        (ry.equal sy left.2.2.1 left.2.2.2)
      exact ⟨same,by rw [same,ec]⟩
    · unfold Line at sx
      exact False.elim (deep.not_line (m := a.1) (by omega) (by omega))
    unfold Line at ry
    exact False.elim (deep.not_line (m := p.2) (by omega) (by omega))
  · subst q
    have deep := vertical_deep rx ry nx nq
    rcases hy with ⟨_,_,sy⟩ | ⟨ec,sx,sy⟩ | ⟨_,_,_,_,_,_⟩
    · unfold Line at sy
      exact False.elim (deep.not_line (m := a.2) (by omega) (by omega))
    · have same := Prod.ext (rx.equal sx left.1 left.2.1)
        (deep.interior sy left.2.2.1 left.2.2.2)
      exact ⟨same,by rw [same,ec]⟩
    unfold Line at rx
    exact False.elim (deep.not_line (m := p.1) (by omega) (by omega))
  subst p q
  obtain ⟨dx,dy⟩ := diagonal_deep rx ry lo hi nx nq
  rcases hy with ⟨_,_,sy⟩ | ⟨_,sx,_⟩ | ⟨ea,ec,_⟩
  · unfold Line at sy
    exact False.elim (dy.not_line (m := a.2) (by omega) (by omega))
  · unfold Line at sx
    exact False.elim (dx.not_line (m := a.1) (by omega) (by omega))
  exact ⟨ea.symm,ec.symm⟩

theorem Fits.meet (hx : b.Fits p q x) (hy : b.Fits a c y)
    (diff : ¬ (p = a ∧ q = c)) (short : (MD x y : Int) ≤ b.R) :
    ∃ r, (r = p ∨ r = q) ∧ (r = a ∨ r = c) ∧ b.Close r x (4*b.R) ∧ b.Close r y (4*b.R) := by
  have width := b.thick
  by_cases front : b.Close p x (3*b.R)
  · have next := front.next short
    exact ⟨p,.inl rfl,hy.pin (next.mono (by omega)),front.mono (by omega),next⟩
  by_cases back : b.Close q x (3*b.R)
  · have next := back.next short
    exact ⟨q,.inr rfl,hy.pin (next.mono (by omega)),back.mono (by omega),next⟩
  exact False.elim (diff (hx.exclusive hy front back short))

#print axioms Fits.exclusive
#print axioms Fits.meet

end Grid.Scale
