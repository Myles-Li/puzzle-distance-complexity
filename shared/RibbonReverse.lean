-- SPDX-License-Identifier: MIT
-- 各路径按有向弧翻转时，占格、内点、端点和无向单位边保持不变。
import RibbonPath
namespace RibbonLayout.Path
open TileCharge
variable {p : Path} {x y : Cell}

@[simp] theorem rev_end : p.rev.End x ↔ p.End x := by
  simp only [End,rev_start,rev_finish,or_comm]

@[simp] theorem rev_interior : p.rev.Interior x ↔ p.Interior x := by
  constructor
  · rintro ⟨i,hi,h,rfl⟩
    change i<p.len at h
    exact ⟨p.len-i,by omega,by omega,rfl⟩
  rintro ⟨i,hi,h,rfl⟩
  refine ⟨p.len-i,by omega,by simp only [rev]; omega,?_⟩
  simp only [rev]; rw [show p.len-(p.len-i)=i by omega]

@[simp] theorem rev_at : p.rev.At x y ↔ p.At x y := by
  constructor
  · rintro ⟨i,hi,e⟩
    change i<p.len at hi
    refine ⟨p.len-(i+1),by omega,?_⟩
    rw [show p.len-(i+1)+1=p.len-i by omega]
    simp only [rev] at e
    exact e.elim (fun a => Or.inr a.symm) (fun b => Or.inl b.symm)
  rintro ⟨i,hi,e⟩
  refine ⟨p.len-(i+1),by simp only [rev]; omega,?_⟩
  simp only [rev]
  rw [show p.len-(p.len-(i+1))=i+1 by omega,
      show p.len-(p.len-(i+1)+1)=i by omega]
  exact e.elim (fun a => Or.inr a.symm) (fun b => Or.inl b.symm)

@[simp] theorem rev_first (p : Path) : p.rev.first=p.last := rfl
theorem rev_last (h : p.Simple) : p.rev.last=p.first := by
  have := h.pos
  simp only [last,rev,first]
  rw [show p.len-(p.len-1)=1 by omega]

end RibbonLayout.Path
#print axioms RibbonLayout.Path.rev_at
#print axioms RibbonLayout.Path.rev_interior
