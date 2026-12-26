-- SPDX-License-Identifier: MIT
-- 四条匹配的断点。穿越一框时新落定四段，其余四段保留到下一框。
import RibbonBundle
import RibbonStretch
namespace Weave
open ArcNet Wire Site RibbonLayout
variable {X C A : Type} {u : FrameSpec X C} {cs : List Nat}

structure Cursor (s : Places X C (Site A)) (R : Spot X C → Spot X C → Prop)
    (p : Tip C) (z : Tag C) : Prop where
  old : ∀ x, R (s.dst (.old x)) (s.src (.old x))
  front₀ : s.dst bot = tipAt p true 0
  front₁ : s.src low = tipAt p true 1
  front₂ : s.dst high = tipAt p true 2
  front₃ : s.src top = tipAt p true 3
  end₀ : s.src bot = tipAt (.cap z) false 0
  end₁ : s.dst low = tipAt (.cap z) false 1
  end₂ : s.src high = tipAt (.cap z) false 2
  end₃ : s.dst top = tipAt (.cap z) false 3

variable {s : Places X C (Site A)} {p : Tip C} {z : Tag C}
    {R : Spot X C → Spot X C → Prop}

theorem cursor_open {b : Places X C A} (h : Fixed b R) (w : Band C) :
    Cursor (inserted b w) R (.cap w.1) w.2 := ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cursor_close (a : Cursor s R p z) (b : Bundle R p (.cap z)) : Fixed s R := by
  intro x
  cases x with
  | old v => exact a.old v
  | top => rw [a.end₃,a.front₃]; exact b 3
  | high => rw [a.front₂,a.end₂]; exact b 2
  | low => rw [a.end₁,a.front₁]; exact b 1
  | bot => rw [a.front₀,a.end₀]; exact b 0

theorem cursor_step (a : Cursor s R p z) {i : Nat} (b : Bundle R p (.pivot i)) :
    Cursor (stretched i s) R (.pivot i) z := by
  refine ⟨?_,rfl,rfl,rfl,rfl,a.end₀,a.end₁,a.end₂,a.end₃⟩
  intro x
  cases x with
  | old v => exact a.old v
  | top =>
    change R (.pivot i 3) (s.src top)
    rw [a.front₃]; exact b 3
  | high =>
    change R (s.dst high) (.pivot i 2)
    rw [a.front₂]; exact b 2
  | low =>
    change R (.pivot i 1) (s.src low)
    rw [a.front₁]; exact b 1
  | bot =>
    change R (s.dst bot) (.pivot i 0)
    rw [a.front₀]; exact b 0

theorem road_bundle {x y : Tip C} (r : Connected u cs x y) : Bundle (Firm u cs) x y :=
  fun k => .through r k

theorem inner_bundle {i : Nat} (h : i < cs.length) (j : Fin 3) :
    Bundle (Firm u cs) (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) :=
  fun k => .inside h j k

theorem road_index {i : Nat} (q : Bridge.Schedule u.columns cs)
    (h : Connected u cs p (.pivot i)) : i < cs.length := by
  have b := Bridge.target_valid q h.valid
  rw [h.goes] at b
  exact b

theorem base_fixed (u : FrameSpec X C) (cs : List Nat) :
    Fixed (basePlaces u.order) (Firm u cs) := by
  intro x
  cases x with
  | main v =>
    have t := Firm.frame (u := u) (cs := cs) (.main (u.order.prev v))
    simp only [frameNext,u.order.right] at t
    exact t
  | aux j k =>
    have t := Firm.frame (u := u) (cs := cs) (.aux j (Bosboom.succ k))
    simp only [frameNext,Bosboom.prev_next] at t
    exact t

end Weave

