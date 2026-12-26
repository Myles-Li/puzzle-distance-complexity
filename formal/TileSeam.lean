-- SPDX-License-Identifier: MIT
import TileTee
/-!
一条接缝的两侧称为相配。若两条线的编号相同，
且一切沿接缝封闭的谓词在这两条线上等价，便可沿一列方片传递。
-/
namespace Tiles
open Face TileCharge Coarse
abbrev Piece := Cell × Nat
namespace Mosaic
def dye (g : Mosaic) (x : Piece) := g.tint x.1 x.2
def pass (g : Mosaic) (b : Cell) (p : Port) (i : Nat) :=
  (p,i)∈(g.tile b).exits
def fits (g : Mosaic) (b : Cell) (p : Port) (i : Nat) :=
  ∃ k, g.pass (p.neighbor b) p.flip k ∧ g.tint b i=g.tint (p.neighbor b) k
def done (g : Mosaic) (b : Cell) (ps : List (Port × Nat)) :=
  ∀ p i, (p,i)∈ps → g.fits b p i

def Linked (g : Mosaic) (a b : Piece) :=
  g.dye a = g.dye b ∧
    ∀ F, g.develop.Closed (g.dye a) F → (F a.1 a.2 ↔ F b.1 b.2)

def Seam (g : Mosaic) (a b : Piece) (p : Port) :=
  g.pass a.1 p a.2 ∧ g.pass b.1 p.flip b.2 ∧ p.neighbor a.1=b.1 ∧ g.dye a=g.dye b

variable {g : Mosaic} {a b c : Piece} {p : Port} {x y : Cell} {f : Face}
    {i j : Nat}

theorem Linked.refl (g : Mosaic) (a : Piece) : g.Linked a a :=
  ⟨rfl,fun _ _ => Iff.rfl⟩

theorem Linked.symm (h : g.Linked a b) : g.Linked b a :=
  ⟨h.1.symm,fun F l => (h.2 F (h.1.symm ▸ l)).symm⟩

theorem Linked.trans (h : g.Linked a b) (k : g.Linked b c) : g.Linked a c :=
  ⟨h.1.trans k.1,fun F l => (h.2 F l).trans (k.2 F (h.1 ▸ l))⟩

theorem Seam.localFit (h : g.Seam a b p) :
    g.pass a.1 p a.2 ∧ g.fits a.1 p a.2 := by
  refine ⟨h.1,b.2,?_,?_⟩
  · rw [h.2.2.1]; exact h.2.1
  · rw [h.2.2.1]; exact h.2.2.2

theorem twice (p : Port) : p.flip.flip=p := by
  simp [Port.flip]

theorem seam_inv (p : Port) (x : Cell) : p.flip.neighbor (p.neighbor x)=x := by
  rcases p with ⟨a,b,i⟩
  cases a <;> cases b <;> apply Prod.ext <;> simp [Port.neighbor,Port.flip] <;> omega

theorem Seam.symm (h : g.Seam a b p) : g.Seam b a p.flip := by
  refine ⟨h.2.1,?_,?_,h.2.2.2.symm⟩
  · rw [twice]; exact h.1
  · rw [←h.2.2.1,seam_inv]

theorem Seam.forward (h : g.Seam a b p) (ok : ∀ b, (g.tile b).ok=true)
    {F} (l : g.develop.Closed (g.dye a) F) (ha : F a.1 a.2) : F b.1 b.2 := by
  have next := (Chart.port_iff (ok b.1)).mpr h.2.1
  rw [←h.2.2.1] at next ⊢
  exact l a.1 a.2 p b.2 rfl ((Chart.port_iff (ok _)).mpr h.1) next ha

theorem Seam.link (h : g.Seam a b p) (ok : ∀ b, (g.tile b).ok=true) : g.Linked a b :=
  ⟨h.2.2.2,fun _ e => ⟨h.forward ok e,h.symm.forward ok (h.2.2.2 ▸ e)⟩⟩

theorem seam_step {k : Fin 4} (s : Adj x y)
    (front : g.pass x ((side x y).socket k) i)
    (rear : g.pass y ((side y x).socket (rev k)) j)
    (same : g.tint x i=g.tint y j) :
    g.Seam (x,i) (y,j) ((side x y).socket k) := by
  rw [back s] at rear
  exact ⟨front,by rw [across]; exact rear,(step _ _ _).trans (side_correct s),same⟩

theorem done_append {l r : List (Port × Nat)} :
    g.done x (l++r) ↔ g.done x l ∧ g.done x r := by
  constructor
  · intro h
    exact ⟨fun p i m => h p i ((Chart.inAppend _ _ _).mpr (.inl m)),
      fun p i m => h p i ((Chart.inAppend _ _ _).mpr (.inr m))⟩
  · rintro ⟨l,r⟩ p i m
    exact ((Chart.inAppend _ _ _).mp m).elim (l p i) (r p i)

open Blocks
theorem done_two {k l : Nat} :
    g.done x (two f k l) ↔ g.fits x (f.socket 1) k ∧ g.fits x (f.socket 2) l := by
  constructor
  · intro h; exact ⟨h _ _ (by simp [two]),h _ _ (by simp [two])⟩
  · rintro ⟨a,b⟩ p i m
    simp only [two,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

theorem done_four {k l t u : Nat} :
    g.done x (four f k l t u) ↔ g.fits x (f.socket 0) k ∧ g.fits x (f.socket 1) l ∧
    g.fits x (f.socket 2) t ∧ g.fits x (f.socket 3) u := by
  constructor
  · intro h
    exact ⟨h _ _ (by simp [four]),h _ _ (by simp [four]),
      h _ _ (by simp [four]),h _ _ (by simp [four])⟩
  · rintro ⟨a,b,c,d⟩ p i m
    simp only [four,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

theorem qfour (k : Fin 4) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
  obtain ⟨k,e⟩ := k
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))
  | _+4 => omega

def middle (b : Bool) : Fin 4 := if b then 2 else 1
theorem middle_rev (b : Bool) : rev (middle b) = middle (!b) := by cases b <;> rfl

end Mosaic
end Tiles

