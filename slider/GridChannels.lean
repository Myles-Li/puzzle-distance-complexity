-- SPDX-License-Identifier: MIT
import GridZones
import RootFork

/-!
角落根外格、反侧两星格、开关错配补偿点、四臂口这四类单格的交叠排除。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale} {p q x y : Cell}
variable {v w j n : Nat} {u : Post} {i l : Bool}

def Corridor (d : RootPlan) (i : Bool) (x : Cell) :=
  Units.Has (Corner.root d.depth (d.tip i) i) x
def Stars (d : RootPlan) (i : Bool) (x : Cell) :=
  Units.Has (Corner.stars (d.tip i) i) x
def Reserved (d : RootPlan) (i : Bool) (x : Cell) := Corridor d i x ∨ Stars d (!i) x

theorem Corridor.shape (h : Corridor d i x) :
    0 ≤ along i x ∧ along i x < (d.tip i : Int) ∧
    0 ≤ across i x ∧ across i x < (d.depth : Int) ∧
      (across i x = 0 ∨ along i x ≤ (d.depth : Int)+2) := by
  have f := Corner.fork_static (Corner.sizes d i) h
  have range := Corner.fork_range (Corner.sizes d i) i
  have sc := d.large
  have dep : 0 < d.depth := by unfold RootPlan.depth;omega
  unfold Corner.fork at f range
  split at range <;> split at f <;> omega

theorem Stars.shape (h : Stars d i x) :
    along i x = (d.tip i : Int)-1 ∧ 0 ≤ across i x ∧ across i x ≤ 1 := by
  simp [Stars,Corner.stars,Units.Has,Unit.Has,Unit.tree,Tree.Has] at h
  rcases h with rfl | rfl <;> cases i <;> simp [Corner.loc,coord,along,across] <;> omega

theorem Frame.reserved (f : Frame a d b) (h : Reserved d i x) :
    b.Close source x (4*b.R) := by
  have t := b.thick
  rcases h with root | star
  · have cover := root.shape
    have bound := (f.room)
    have tip := d.tip_lo i
    have bias := f.bias
    unfold RootPlan.allowance at bound
    unfold RootPlan.tip RootPlan.depth at cover
    cases i <;> simp [Scale.Close,source,Scale.row_zero,along,across] at cover ⊢ <;> omega
  have cover := star.shape
  have bound := f.room
  have bias := f.bias
  unfold RootPlan.allowance at bound
  unfold RootPlan.tip at cover
  cases i <;> simp [Scale.Close,source,Scale.row_zero,along,across] at cover ⊢ <;> omega

theorem Corridor.stars (h : Corridor d i x) (other : Stars d (!i) x) : False := by
  have first := h.shape
  have second := other.shape
  have bound := d.tip_lo (!i)
  unfold RootPlan.depth at first
  cases i <;> simp [along,across] at first second bound <;> omega

theorem Stars.no_first (h : Stars d i x) : ¬ Adj corner0 x := by
  intro e
  have loc := h.shape
  have bound := d.tip_lo i
  have sc := d.large
  cases i <;> simp [along,across,corner0,Adj] at loc e <;> omega

theorem CapCell.retreat (hit : CapCell d i x) :
    (d.tip i : Int) ≤ along i x ∨ 2 ≤ across i x := by
  obtain ⟨m,hm,hx⟩ := hit
  simp [Corner.capMarks,Corner.leaves] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Corner.U,Corner.H,Corner.G,Corner.F,Corner.B,stamp_rel,Relative] at hx <;> omega

theorem Reserved.free (h : Reserved d i x) (cap : CapCell d l x ∨ Ray d l x) : False := by
  have sc := d.large
  have bound := d.tip_lo l
  have front : (d.tip l : Int)-2 ≤ along l x ∧
      ((d.tip l : Int) ≤ along l x ∨ 2 ≤ across l x) := by
    rcases cap with head | ray
    · exact ⟨head.hull.1,head.retreat⟩
    unfold Ray at ray
    omega
  rcases h with root | star
  · have pos := root.shape
    unfold RootPlan.depth at pos
    cases i <;> cases l <;> simp [along,across] at pos front <;> omega
  have pos := star.shape
  cases i <;> cases l <;> simp [along,across] at pos front <;> omega

theorem Frame.clear (f : Frame a d b) (h : Reserved d i x) (pipe : Printed a d b x j) :
    False := by
  have hit : (probe d b x j).corner x = true := (f.reserved h).corner
  have loc := (f.one pipe).origin hit (probe_here _ _ _ _)
  change (j = d.P ∧ d.trunk x) ∨ ∃ l, j = d.Q l ∧ (CapCell d l x ∨ Ray d l x) at loc
  rcases loc with ⟨_,trunk⟩ | ⟨l,_,side⟩
  · have sc := d.large
    have lo : 1 < d.depth := by unfold RootPlan.depth; omega
    unfold RootPlan.trunk at trunk
    rcases h with root | star
    · have pos := root.shape
      cases i <;> simp [along,across] at pos <;> omega
    have pos := star.shape
    cases i <;> simp [along,across] at pos <;> omega
  exact h.free side

theorem Frame.no_reserved (f : Frame a d b) (rv : a.real v)
    (z : CrossZone b d.D (a.fork v).pos x) (h : Reserved d i x) : False :=
  f.no_origin rv z (f.reserved h).corner

theorem Frame.no_overlap (f : Frame a d b) (h : Reserved d i x)
    (ok : u.Internal b) (gap : u.Gap b x) : False :=
  (gap.splice ok).away (f.reserved h)

#print axioms Frame.clear
#print axioms Frame.no_reserved
#print axioms Frame.no_overlap

end Grid
