-- SPDX-License-Identifier: MIT
import GridCompile

/-!
普通交口的实格横纵带和其他材料的全局分离。
横纵偏移从左上角算，与下界端采用中心相对坐标相差 (2,2)。
-/
namespace Grid
open TileCharge Physical Coarse
variable {a : Drawing} {d : RootPlan} {b : Scale} {p q x y : Cell}
variable {v w j n : Nat} {u : Post} {i : Bool}

def CrossZone (b : Scale) (D : Nat) (p x : Cell) :=
  b.row p.1 + (3-4*(D:Int)-0) < x.1 ∧ x.1 < b.row p.1 + (4*(D:Int)+0) ∧
  b.row p.2 + (3-4*(D:Int)-0) < x.2 ∧ x.2 < b.row p.2 + (4*(D:Int)+0) ∧
  ((b.row p.1 ≤ x.1 ∧ x.1 ≤ b.row p.1+3) ∨ (b.row p.2 ≤ x.2 ∧ x.2 ≤ b.row p.2+3))

theorem Frame.radius (f : Frame a d b) : 4*(d.D:Int)+50 ≤ b.R := by
  have r := f.room
  unfold RootPlan.allowance at r
  unfold RootPlan.D
  omega

theorem Frame.close_zone (f : Frame a d b) (hit : CrossZone b d.D p x) :
    b.Close p x (4*b.R) := by
  have := f.radius
  unfold CrossZone at hit
  unfold Scale.Close
  omega

theorem Frame.zones (f : Frame a d b)
    (rv : a.real v) (rw : a.real w) (diff : v ≠ w)
    (z : CrossZone b d.D (a.fork v).pos x) :
    ¬ CrossZone b d.D (a.fork w).pos x := by
  intro z'
  have := b.thick
  exact diff (f.drawing.unique _ _ rv rw ((f.close_zone z).unique ((f.close_zone z').mono (by omega))))

theorem Frame.no_tube (f : Frame a d b)
    (rv : a.real v) (z : CrossZone b d.D (a.fork v).pos x)
    (pipe : Printed a d b x j) : False := by
  obtain ⟨ports,west,east,north,south⟩ := f.port pipe rv (f.close_zone z)
  simp [table,Ports.ids] at ports
  simp only [CrossZone] at z
  simp [table,localize,Junction.west,Junction.east,Junction.north,Junction.south]
    at west east north south
  rcases ports with w | e | n | s
  · have := west w
    omega
  · have := east e
    omega
  · have := north n
    omega
  have := south s
  omega

theorem Frame.no_origin (f : Frame a d b)
    (rv : a.real v) (z : CrossZone b d.D (a.fork v).pos x)
    (hit : inCorner b x = true) : False :=
  (f.drawing.off v rv).1 ((f.close_zone z).unique (in_corner hit))

theorem Frame.no_approach (f : Frame a d b)
    (rv : a.real v) (z : CrossZone b d.D (a.fork v).pos x) : ¬ Adj corner0 x := by
  intro e
  have := b.thick
  apply f.no_origin rv z
  unfold inCorner
  rw [adj_md e]
  simp
  omega

theorem Frame.no_first (f : Frame a d b) (pipe : Printed a d b x j) : ¬ Adj corner0 x := by
  intro e
  have := b.thick
  have hit : inCorner b x = true := by unfold inCorner; rw [adj_md e]; simp; omega
  have member : (probe d b x j).corner x = true := hit
  have layout := (f.one pipe).layout member (probe_here _ _ _ _)
  change (j = d.P ∧ d.trunk x) ∨ ∃ i, j = d.Q i ∧ d.branch i x at layout
  have sc := d.large
  simp [corner0,Adj] at e
  rcases layout with ⟨_,main⟩ | ⟨i,_,side⟩
  · unfold RootPlan.trunk RootPlan.depth at main
    omega
  have lo := d.tip_lo i
  cases i <;> simp [RootPlan.branch,along,across] at side <;> omega

theorem CrossZone.within {D : Nat} (z : CrossZone b D p x)
    (west : ∃ y, Upper.On n (b.row p.1 + (3-4*(D:Int)-0),y))
    (east : ∃ y, Upper.On n (b.row p.1 + (4*(D:Int)+0),y))
    (north : ∃ x, Upper.On n (x,b.row p.2 + (3-4*(D:Int)-0)))
    (south : ∃ x, Upper.On n (x,b.row p.2 + (4*(D:Int)+0))) :
    Upper.On n x := by
  obtain ⟨_,wx⟩ := west
  obtain ⟨_,ex⟩ := east
  obtain ⟨_,ny⟩ := north
  obtain ⟨_,sy⟩ := south
  simp [Upper.on_iff] at wx ex ny sy ⊢
  unfold CrossZone at z
  omega

-- 只考虑实际补偿点，不要求整条管的两个方向都付费。
def Post.Gap (u : Post) (b : Scale) (x : Cell) :=
  u.point b x = if u.z then (1,2) else (0,-1)

theorem Post.Gap.splice (gap : u.Gap b x) (ok : u.Internal b) :
    Splice b u.cut.axis u.cut.low x := by
  unfold Internal at ok
  unfold Gap point anchor at gap
  unfold Splice Scale.Line
  split at gap <;> simp at gap <;> omega

theorem Post.Gap.away (gap : u.Gap b x) (ok : u.Internal b)
    (f : Frame a d b) (part : Divides a j u.cut) :
    ¬ inCorner b x = true := by
  intro hit
  have near := in_corner hit
  have span := gap.splice ok
  have ax := span.fits.pin near
  rcases ax with eq | eq
  · have t := b.thick
    rw [eq] at near
    unfold Splice at span
    cases i : u.cut.axis <;> simp [Scale.Close,along,i] at span near <;> omega
  · have high : a.At u.cut.low (ahead u.cut.axis u.cut.low) j := part.wire
    have rev := at_flip high
    rw [← eq] at rev
    have start := f.drawing.start _ _ rev
    have bad : source.1 + source.2 > u.cut.low.1 + u.cut.low.2 := by
      rw [eq]
      exact divider_order u
    rcases start with ⟨xy,_⟩ | ⟨xy,_⟩ | ⟨xy,_⟩ <;>
      simp [xy,source,elbow,east,south] at bad

theorem Frame.no_gap (f : Frame a d b)
    (z : CrossZone b d.D (a.fork v).pos x)
    (ok : u.Internal b) (gap : u.Gap b x) : False :=
  (gap.splice ok).away (f.close_zone z)


theorem Post.Gap.empty (gap : u.Gap b x) : ¬ u.Section b x := by
  simp only [Section,labels,leaf_low,leaf_high,middle]
  unfold Gap at gap
  split at gap <;> rw [gap] <;> decide

theorem Post.Gap.exclusive {z : Post} {k : Nat} (f : Frame a d b)
    (part : Divides a j u.cut) (part' : Divides a k z.cut)
    (ok : u.Internal b) (ok' : z.Internal b)
    (gap : u.Gap b x) (gap' : z.Gap b x) : j = k := by
  have width := b.thick
  have fit : b.Fits u.cut.low u.cut.high x := (gap.splice ok).fits
  have other : b.Fits z.cut.low z.cut.high x := (gap'.splice ok').fits
  obtain ⟨p,q⟩ := fit.exclusive other
    (fun hit => (gap.splice ok).away (hit.mono (by omega)))
    (fun hit => (gap.splice ok).away (hit.mono (by omega))) (by simp [MD];omega)
  have same := part.wire
  rw [p,q] at same
  exact f.drawing.owner _ _ _ _ same part'.wire

theorem Post.Gap.not_box {k : Kit} {l : Nat} (h : k.Ready n)
    (code : k.post j = some u) (gap : u.Gap k.size x)
    (st : k.raw.Stamped l x) : False := by
  obtain ⟨_,part,ok,_⟩ := h.post j u code
  obtain ⟨p,q,wire,ink,skin⟩ := st
  have width := k.size.thick
  have fit : k.size.Fits u.cut.low u.cut.high x := (gap.splice ok).fits
  obtain ⟨lo,hi⟩ := fit.exclusive (h.frame.fits wire ink)
    (fun hit => (gap.splice ok).away (hit.mono (by omega)))
    (fun hit => (gap.splice ok).away (hit.mono (by omega))) (by simp [MD];omega)
  subst p q
  have eq := h.frame.drawing.owner _ _ _ _ part.wire wire
  subst l
  exact gap.empty (skin _ code rfl rfl)

theorem Post.Gap.no_first (gap : u.Gap b x) (ok : u.Internal b) : ¬ Adj corner0 x := by
  intro e
  have width := b.thick
  apply (gap.splice ok).away (q := source)
  simp [Scale.Close,source,Scale.row_zero]
  simp [Adj,corner0] at e
  omega

#print axioms Frame.zones
#print axioms Frame.no_tube
#print axioms CrossZone.within
#print axioms Post.Gap.not_box
#print axioms Post.Gap.exclusive

end Grid
