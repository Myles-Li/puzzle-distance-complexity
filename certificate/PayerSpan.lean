-- SPDX-License-Identifier: MIT
-- 一条格点链作为另一条格点链的完整连续片段，因而链内任意指定转折顺序都保持。
import PayerArc
open ClearRows
namespace Geo.Comb.Arc
variable {a b c d e f v w : XY} {p : Arc a b} {q : Arc c d} {r : Arc e f}

def Span (p : Arc a b) (q : Arc c d) :=
  ∃ off : Nat, ∀ i, i<p.count → off+i<q.count ∧ q.point (off+i)=p.point i

theorem Span.self (p : Arc a b) : p.Span p := ⟨0,by intro i hi;simp [hi]⟩

theorem Span.left {edge : Adj e d} {clear : q.Apart r} (h : p.Span q) :
    p.Span (q.cat r edge clear) := by
  obtain ⟨off,place⟩ := h
  refine ⟨off,?_⟩
  intro i hi
  obtain ⟨bound,eq⟩ := place i hi
  exact ⟨by simp only [cat];omega,by simp only [cat,if_pos bound,eq]⟩

theorem Span.right {edge : Adj c f} {clear : r.Apart q} (h : p.Span q) :
    p.Span (r.cat q edge clear) := by
  obtain ⟨off,place⟩ := h
  refine ⟨r.count+off,?_⟩
  intro i hi
  obtain ⟨bound,eq⟩ := place i hi
  refine ⟨by simp only [cat];omega,?_⟩
  simp only [cat,if_neg (by omega : ¬ r.count+off+i<r.count)]
  rwa [show r.count+off+i-r.count=off+i by omega]

theorem Span.step (h : p.Span q) (s : p.Step v w) : q.Step v w := by
  obtain ⟨off,place⟩ := h
  obtain ⟨i,hi,first,last⟩ := s
  obtain ⟨_,e⟩ := place i (by omega)
  obtain ⟨bound,f⟩ := place (i+1) hi
  exact ⟨off+i,by omega,e.trans first,by rw [Nat.add_assoc,f,last]⟩

#print axioms Span.left
#print axioms Span.right
#print axioms Span.step
end Geo.Comb.Arc
