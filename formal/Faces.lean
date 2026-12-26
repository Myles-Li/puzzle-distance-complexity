-- SPDX-License-Identifier: MIT
import TileGrid
/-!
端口 0、1、2、3 始终按顺时针编号。跨越接缝时编号颠倒。
-/
namespace Tiles
open TileCharge Coarse
inductive Face where
  | n | e | s | w
  deriving DecidableEq, Repr

namespace Face
def opposite : Face → Face
  | n => s | s => n | w => e | e => w

def around (f : Face) : Cell → Cell :=
  match f with
  | n => northOf | e => eastOf | s => southOf | w => westOf

def rev (i : Fin 4) : Fin 4 := ⟨3-i.val,by omega⟩

def socket (f : Face) (i : Fin 4) : Port :=
  match f with
  | n => ⟨true,false,i⟩
  | e => ⟨false,true,i⟩
  | s => ⟨true,true,rev i⟩
  | w => ⟨false,false,rev i⟩

def ord : Face → Nat
  | n => 0 | e => 1 | s => 2 | w => 3

def gap (f g : Face) := (g.ord+4-f.ord)%4
def sweep (r f g : Face) := gap r f < gap r g
instance (r f g : Face) : Decidable (sweep r f g) := by unfold sweep; infer_instance

theorem rev_rev (i : Fin 4) : rev (rev i)=i := by
  apply Fin.ext
  simp only [rev]
  omega

theorem across (f : Face) (i : Fin 4) : (f.socket i).flip = f.opposite.socket (rev i) := by
  cases f <;> simp [Port.flip,socket,opposite,rev_rev]

theorem step (f : Face) (i : Fin 4) (p : Cell) : (f.socket i).neighbor p = f.around p := by
  cases f <;> rfl

theorem return_step (f : Face) (p : Cell) : f.opposite.around (f.around p)=p := by
  cases f <;> apply Prod.ext <;>
    simp [opposite,around,northOf,westOf,southOf,eastOf] <;> omega

theorem across_step (f : Face) (p : Cell) : Adj p (f.around p) := by
  cases f <;> simp [around,Adj,northOf,westOf,southOf,eastOf] <;> omega

theorem around_inj {f g : Face} {p : Cell} (h : f.around p = g.around p) : f=g := by
  cases f <;> cases g <;> simp [around,northOf,westOf,southOf,eastOf] at h ⊢ <;> omega

def side (x y : Cell) := if y=westOf x then w else
  if y=eastOf x then e else if y=northOf x then n else s

theorem side_correct {x y : Cell} (h : Adj x y) : (side x y).around x=y := by
  unfold side
  split
  · exact Eq.symm ‹_›
  split
  · exact Eq.symm ‹_›
  split
  · exact Eq.symm ‹_›
  rcases Chart.adjacent h with u|u|u|u <;> first | contradiction | exact u.symm

theorem side_around (x : Cell) (f : Face) : side x (f.around x)=f :=
  around_inj (side_correct (across_step _ _))

theorem back {x y : Cell} (h : Adj x y) : side y x=(side x y).opposite := by
  have e := return_step (side x y) x
  rw [side_correct h] at e
  exact around_inj ((side_correct (by unfold Adj at *; omega : Adj y x)).trans e.symm)

end Face
end Tiles

