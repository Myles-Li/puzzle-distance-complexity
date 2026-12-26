-- SPDX-License-Identifier: MIT
import LoomStore
/-!
在同一条带上完成编码、暂停及恢复。单带接口在此没有几何假设。
-/
open Belt ClearRows Parking OptimalSearch OptimalSearch.Sliding.Hard
namespace Loom
def strip {T : Type} {d : Data T} {a : Int} {q r : Nat}
    (z : Scale d.L d.R r) (g : Range d a q) (p₀ : Pick r) : Strip d a r where
  before p := seal a d.L d.R p r
  after := seal a d.L d.R p₀ (31*r)
  lock := fun p v m => seal_off _ _ _ _ _ _ m
  release := fun v m => seal_off _ _ _ _ _ _ m
  keep := fun p _ h => seal_keep z p g.start h (by omega)
  decode := by
    intro p f h
    apply sim_inj z a p f
    intro v ins
    obtain ⟨region,hi,_⟩ := inside_board z g.start ins
    have m : InBoard d.n v := by
      have := g.start
      have := g.rows
      have := g.last
      have := g.endp
      unfold InBoard
      unfold Zone at region
      omega
    rw [←visible z g.start p ins,←visible z g.start f ins]
    exact h v region m
  forward := fun c x solid blank ready => ⟨_,outward z g c solid blank ready,rfl,fun _ => rfl⟩
  back := fun c _ _ ok blank rdy oy by' agree away =>
    finish_load z g c p₀ ok blank rdy oy by' agree away

def supply {n : Nat} (big : 65536≤n) : Supply (tileset n (n/8192)) (n/8192) :=
  fun _ g => strip (by constructor; omega; simp only [tileset]; omega) g
    (choice _ ⟨0,base_pos _⟩)

#print axioms supply
end Loom
