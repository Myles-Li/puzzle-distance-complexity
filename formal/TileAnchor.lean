-- SPDX-License-Identifier: MIT
import TileSeam
import PipeEndpoints

/-!
把每段实际用到的线沿接缝送回唯一出生点。普通管每管一个出生点。
角落的 P 有两个出生点，Q 两色各有一个。
-/
namespace Tiles.Mosaic
open TileCharge Coarse DirectedTRVB
variable {W : Type} [DecidableEq W]
def Ground (g : Mosaic) (u : Enum W) (home : Tube W → Piece) (x : Piece) : Prop :=
  (∃ k : Fin 4, g.Linked x (source,k.val)) ∨
  (∃ t, t∈ordinary u ∧ g.dye x=idPipe u t ∧ g.Linked x (home t))

variable {g : Mosaic} {u : Enum W} {home : Tube W → Piece} {x y : Piece} {m : Int}

theorem Ground.move (h : g.Ground u home x) (e : g.Linked y x) :
    g.Ground u home y := by
  rcases h with ⟨k,h⟩|⟨t,n,d,h⟩
  · exact .inl ⟨k,e.trans h⟩
  · exact .inr ⟨t,n,e.1.trans d,e.trans h⟩

theorem Ground.regular (h : g.Ground u home x) (ok : g.Sound m P Q)
    {j : Nat} (e : g.dye x=j) (z : j∈rest u) :
    ∃ t, t∈ordinary u ∧ idPipe u t=j ∧ g.Linked x (home t) := by
  rcases h with ⟨k,h⟩|⟨t,n,d,h⟩
  · have r := h.1.symm.trans e
    rcases qfour k with rfl|rfl|rfl|rfl
    · exact False.elim (not_Q u false ((r.symm.trans ok.dyes.1) ▸ z))
    · exact False.elim (not_P u ((r.symm.trans ok.dyes.2.1) ▸ z))
    · exact False.elim (not_P u ((r.symm.trans ok.dyes.2.2.1) ▸ z))
    · exact False.elim (not_Q u true ((r.symm.trans ok.dyes.2.2.2) ▸ z))
  · exact ⟨t,n,d.symm.trans e,h⟩

theorem Ground.special (h : g.Ground u home x) {j : Nat} (e : g.dye x=j) (z : j∉rest u) :
    ∃ k : Fin 4, g.Linked x (source,k.val) ∧ g.tint source k.val=j := by
  rcases h with ⟨k,h⟩|⟨t,n,d,_⟩
  · exact ⟨k,h,h.1.symm.trans e⟩
  · exact False.elim (z (List.mem_map.mpr ⟨t,n,d.symm.trans e⟩))

theorem restore (ok : g.Sound m P Q)
    (all : ∀ b i, i ∈ (g.tile b).nums → g.Ground u home (b,i))
    (ordinary : ∀ j, j∈rest u → ∃ b i, g.develop.Used b i ∧ g.tint b i=j) :
    g.develop.Fibers P Q (rest u) := by
  refine ⟨ordinary,?_,?_,?_⟩
  · rintro j m F cl ⟨b,i,h,e,z⟩ c k h' e'
    obtain ⟨s,s',a,f⟩ := (all b i ((uses (ok.ok b)).mp h)).regular ok e m
    obtain ⟨t,t',d,l⟩ := (all c k ((uses (ok.ok c)).mp h')).regular ok e' m
    have same := ordinary_inj u s' t' (a.trans d.symm)
    subst t
    exact ((f.trans l.symm).2 F (by change g.dye (b,i)=j at e; rw [e]; exact cl)).mp z
  · intro F cl base b i used e
    obtain ⟨k,h,d⟩ := (all b i ((uses (ok.ok b)).mp used)).special e (not_P u)
    change g.dye (b,i)=P at e
    apply (h.2 F (by rw [e]; exact cl)).mpr
    obtain ⟨_,_,a,c,_⟩ := Chart.center (ok.ok _) ok.root
    rcases qfour k with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : Q false≠P) (ok.dyes.1.symm.trans d))
    · exact base false 1 (touch.mpr a)
    · exact base true 2 (touch.mpr c)
    · exact False.elim ((by decide : Q true≠P) (ok.dyes.2.2.2.symm.trans d))
  · intro t F cl base b i used e
    obtain ⟨k,h,d⟩ := (all b i ((uses (ok.ok b)).mp used)).special e (not_Q u t)
    change g.dye (b,i)=Q t at e
    apply (h.2 F (by rw [e]; exact cl)).mpr
    obtain ⟨a,c,_⟩ := Chart.center (ok.ok _) ok.root
    have np : P≠Q t := by cases t <;> decide
    rcases qfour k with rfl|rfl|rfl|rfl
    · have eq := ok.dyes.1.symm.trans d
      cases t
      · exact base 0 (touch.mpr a)
      contradiction
    · exact False.elim (np (ok.dyes.2.1.symm.trans d))
    · exact False.elim (np (ok.dyes.2.2.1.symm.trans d))
    · have eq := ok.dyes.2.2.2.symm.trans d
      cases t
      · contradiction
      exact base 3 (touch.mpr c)

#print axioms restore
end Tiles.Mosaic

