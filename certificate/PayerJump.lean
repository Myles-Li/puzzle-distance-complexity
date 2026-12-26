-- SPDX-License-Identifier: MIT
-- 把两次进出外路的动作单独剥掉，保留从 F 出发又回到 F 的合法闭合滑步。
import PayerOverlay
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis Nest
variable {n k h j i a z d q : Nat} {e : Int} {v : XY}
  {room : Room n k h (edge q)} {r : Road n k h e} {l : Loom n k h}

def Loom.centerLoop (l : Loom n k h) (j i : Nat) :=
  compose (line (gateAt n j i) (corner n j i))
    (compose (l.circles j i) (line (above n j i) (gateAt n j i)))

theorem Loom.center_sound (l : Loom n k h) (room : Room n k h e)
    (hj : j≤h) (hi : i<k) :
    Sound n (gateAt n j i) (gateAt n j i) (l.centerLoop j i) := by
  apply Sound.join (b:=corner n j i)
  · exact sound_step (room.valid (by simp only [lower,zone];omega)).1 (ab n j i)
  apply Sound.join (b:=above n j i)
  · exact l.sound_circles hj hi
  exact sound_step (room.valid (port_here hj hi)).1 (ca n j i)

theorem Loom.center_moves (l : Loom n k h) (hj : j≤h) (hi : i<k)
    (off : v≠gateAt n j i) : l.centerLoop j i v=l.net v := by
  have fa : gateAt n j i≠corner n j i := fun eq => by
    have := actual_inj eq
    simp [port,lower] at this
  by_cases isD : v=corner n j i
  · subst v
    have rest := l.branch hj hi fa
    rw [l.net_fixes] at rest
    simp [centerLoop,compose,line_adj (ab n j i),line_adj (ca n j i),rest,l.net_moves hj hi]
  have outE : (l.net v).pos≠gateAt n j i := by
    rcases l.p.move v with h1|h1
    · rcases l.s.move v with h2|h2
      · simpa only [Loom.net,compose,h1,h2] using off
      simp only [Loom.net,compose,h1]
      exact fun eq => l.skips2 j i (eq ▸ h2.2.1)
    rcases l.s.move (l.p.spin v).pos with h2|h2
    · simp only [Loom.net,compose,h2]
      exact fun eq => l.skips1 j i (eq ▸ h1.2.1)
    exact fun eq => l.skips2 j i (eq ▸ h2.2.1)
  simp [centerLoop,compose,line_adj (ab n j i),line_adj (ca n j i),isD,l.branch hj hi isD,outE]

-- 连续道路从边界行到最底行，途中必到达各行。
theorem Road.row_hit (r : Road n k h e) {m : Nat} {row : Int}
    (hi : m<r.path.count) (low : e≤row) (high : row≤(r.spot m).1) :
    ∃ d,d≤m ∧ (r.spot d).1=row := by
  induction m with
  | zero =>
    rw [r.start] at high
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [r.start]
    exact Int.le_antisymm low high
  | succ m ih =>
    by_cases eq : (r.spot (m+1)).1=row
    · exact ⟨_,Nat.le_refl _,eq⟩
    have touch := r.edge hi
    unfold Adj at touch
    obtain ⟨d,h,e⟩ := ih (by omega) (by omega)
    exact ⟨d,by omega,e⟩

theorem Road.match_axis (r : Road n k h e) (room : Room n k h e)
    (hj : j≤h) (hi : i<k) (axis : Bool) :
    ∃ d,d≤r.endIdx ∧ mainAxis axis (r.spot d)=mainAxis axis (gateAt n j i) := by
  cases axis with
  | true =>
    have le := (region_valid room (gate_inside hj hi)).2.2
    apply r.row_hit r.last_bound (Int.le_of_lt le)
    rw [r.last]
    exact (region_valid room (gate_inside hj hi)).1.2.1
  | false =>
    obtain ⟨d,len,eq⟩ := r.access hj hi
    exact ⟨d,Nat.le_of_lt len,by rw [eq];rfl⟩

theorem Road.change_order (r : Road n k h e) (l : Loom n k h) (hd : d≤r.endIdx) :
    compose (r.run d r.endIdx) l.net=compose l.net (r.run d r.endIdx) := by
  funext x
  by_cases on : region n k h x
  · rw [idle_before (r.rest hd r.last_bound on),idle_after (r.rest hd r.last_bound (l.net_in on))]
  rw [idle_before (l.net_out on),idle_after (l.net_out (r.exterior hd r.last_bound on))]

theorem Road.whole (r : Road n k h e) (l : Loom n k h) (hd : d≤r.endIdx) :
    compose (compose (r.run d r.endIdx) l.net) (r.run 0 d)=compose l.net r.base := by
  rw [r.change_order l hd,compose_assoc,r.split_run hd,Road.base]

#print axioms Loom.center_sound
#print axioms Loom.center_moves
#print axioms Road.match_axis
#print axioms Road.whole
-- MARKER
end Geo.Comb
