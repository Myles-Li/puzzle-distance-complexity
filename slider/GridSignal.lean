-- SPDX-License-Identifier: MIT
import GridInk

/-!
由放大格点分离推出实格管的两类接触。根部单独归类，余者由唯一普通交口解释。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale}
variable {p q x y : Cell} {i : Bool} {j k v : Nat}

theorem at_flip (wire : a.At p q j) : a.At q p j := Or.symm wire

theorem end_at (wire : a.At p q j) {r : Cell} (endp : r = p ∨ r = q) :
    ∃ t, a.At r t j := by
  rcases endp with rfl | rfl
  · exact ⟨_,wire⟩
  exact ⟨_,at_flip wire⟩

theorem Scale.Close.corner (h : b.Close source x (4*b.R)) : inCorner b x = true := by
  simp [Close,source,row_zero] at h
  simp [inCorner,corner0,MD]
  omega

theorem in_corner (h : inCorner b x = true) : b.Close source x (9*b.R) := by
  have := b.thick
  simp [inCorner,corner0,MD] at h
  simp [Scale.Close,source,Scale.row_zero]
  omega

theorem Print.close (pr : Print a d b) (tx : d.tube x = some j) (ty : d.tube y = some k)
    (diff : j ≠ k) (le : MD x y ≤ d.allowance+2) :
    (d.corner x = true ∧ d.corner y = true) ∨
    (d.corner x = false ∧ d.corner y = false ∧
      ∃ v, a.real v ∧ b.Close (a.fork v).pos x (4*b.R) ∧ b.Close (a.fork v).pos y (4*b.R)) := by
  obtain ⟨p,q,px,ix⟩ := pr.ink _ _ tx
  obtain ⟨r,s,ry,iy⟩ := pr.ink _ _ ty
  have ne : ¬ (p = r ∧ q = s) := by
    rintro ⟨rfl,rfl⟩
    exact diff (pr.drawing.owner _ _ _ _ px ry)
  have thick := pr.room
  obtain ⟨t,u,w,nx,ny⟩ := (ix.fits pr).meet (iy.fits pr) ne (by omega)
  obtain ⟨u',hit⟩ := end_at px u
  obtain ⟨w',hit'⟩ := end_at ry w
  rw [pr.corner]
  rcases pr.drawing.meet _ _ _ _ _ hit hit' diff with eq | ⟨v,real,loc⟩
  · subst t
    exact .inl ⟨nx.corner,ny.corner⟩
  subst t
  have away := (pr.drawing.off _ real).1
  have off : ∀ z, b.Close (a.fork v).pos z (4*b.R) → inCorner b z = false := by
    intro z hz
    cases h : inCorner b z with
    | false => rfl
    | true => exact False.elim (away (hz.unique (in_corner h)))
  exact .inr ⟨off x nx,off y ny,v,real,nx,ny⟩

theorem Print.split (pr : Print a d b) (tx : d.tube x = some j) (ty : d.tube y = some k)
    (diff : j ≠ k) (le : MD x y ≤ d.allowance+2) : d.corner x = d.corner y := by
  rcases pr.close tx ty diff le with ⟨hx,hy⟩ | ⟨hx,hy,_⟩ <;> exact hx.trans hy.symm

theorem Print.home (pr : Print a d b) (le : MD corner0 x ≤ d.allowance + 2) :
    d.corner x = true := by
  rw [pr.corner]
  have := pr.room
  simp [inCorner]
  omega

theorem Print.forward (pr : Print a d b) (wire : a.At p (ahead i p) j) : ahead i p ≠ source := by
  intro eq
  have rev := at_flip wire
  rw [eq] at rev
  have shape := pr.drawing.start _ _ rev
  rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> cases i <;>
    simp [ahead,eastOf,southOf,source,elbow,east,south] at eq

theorem Print.axis (pr : Print a d b) (wire : a.At source (ahead i source) j) : j = d.Q i := by
  have which := pr.drawing.start _ _ wire
  cases i <;> simp [ahead,eastOf,southOf,NearStart,source,elbow,east,south] at which <;> assumption

def Ray (d : RootPlan) (i : Bool) (x : Cell) :=
  (d.tip i : Int)+2 ≤ along i x ∧ 0 ≤ across i x ∧ across i x ≤ 3

def FromCorner (d : RootPlan) (x : Cell) (j : Nat) :=
  (j = d.P ∧ d.trunk x) ∨ ∃ i, j = d.Q i ∧ (CapCell d i x ∨ Ray d i x)

theorem Ink.at_origin (ink : Ink a d b p q x) (pr : Print a d b)
    (wire : a.At p q j) (flag : d.corner x = true) : FromCorner d x j := by
  rw [pr.corner] at flag
  have close := in_corner flag
  have edge := (ink.fits pr).pin close
  unfold FromCorner
  cases ink with
  | @line i p x h =>
    have eq := edge.resolve_right (Ne.symm (pr.forward wire))
    subst p
    refine .inr ⟨i,pr.axis wire,.inr ⟨h.2.2.2.2 rfl,?_⟩⟩
    have zero : b.row (across i source) = 0 := by cases i <;> exact b.row_zero
    have lo := h.2.2.1
    have hi := h.2.2.2.1
    rw [zero] at lo hi
    exact ⟨lo,by omega⟩
  | @joint i p x h =>
    have eq := edge.resolve_right (Ne.symm (pr.forward wire))
    subst p
    have := b.thick
    cases i <;>
      simp [Splice,Scale.Close,along,across,source,Scale.row_zero] at h close <;> omega
  | head h => exact .inr ⟨_,pr.axis wire,.inl h⟩
  | trunk _ h =>
    have which := pr.drawing.start _ _ wire
    simp [NearStart,elbow,east,south] at which
    have loc := Stair.bend_bound h
    exact .inl ⟨which,by unfold RootPlan.trunk; omega⟩

theorem Print.origin (pr : Print a d b)
    (flag : d.corner x = true) (tx : d.tube x = some j) : FromCorner d x j := by
  obtain ⟨_,_,wire,ink⟩ := pr.ink _ _ tx
  exact ink.at_origin pr wire flag

theorem Print.layout (pr : Print a d b) (flag : d.corner x = true) (tx : d.tube x = some j) :
    (j = d.P ∧ d.trunk x) ∨ ∃ i, j = d.Q i ∧ d.branch i x := by
  rcases pr.origin flag tx with trunk | ⟨i,eq,cap | ray⟩
  · exact .inl trunk
  · have loc := cap.hull
    exact .inr ⟨i,eq,by unfold RootPlan.branch; omega⟩
  unfold Ray at ray
  exact .inr ⟨i,eq,by unfold RootPlan.branch; omega⟩

theorem Print.no_start (pr : Print a d b) : d.tube corner0 = none := by
  cases h : d.tube corner0 with
  | none => rfl
  | some j =>
    have flag := pr.home (x := corner0) (by simp [MD])
    have sc := d.large
    rcases pr.layout flag h with ⟨_,trunk⟩ | ⟨i,_,ray⟩
    · simp [RootPlan.trunk,RootPlan.depth,corner0] at trunk
      omega
    have lower := d.tip_lo i
    cases i <;> simp [RootPlan.branch,along,across,corner0] at ray <;> omega

#print axioms Print.close
#print axioms Print.layout
#print axioms Print.no_start

end Grid
