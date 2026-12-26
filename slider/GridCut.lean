-- SPDX-License-Identifier: MIT
import GridPost

/-!
由粗管的一条切边及其两侧顶点标记，定义真实管格的远侧。
任意弯折或接缝均可。未走中桥的近邻格不会在别处跨越两侧。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale} {u : Post}
variable {p q x y r : Cell} {j k v : Nat}

def Post.Half (u : Post) (b : Scale) (p q x : Cell) :=
  if p = u.cut.low ∧ q = u.cut.high then far_side (u.frame b x)
  else u.cut.side p = u.z

def Post.Far (u : Post) (a : Drawing) (d : RootPlan) (b : Scale) (j : Nat) (x : Cell) :=
  d.tube x = some j ∧ ∃ p q, a.At p q j ∧ b.Fits p q x ∧ u.Half b p q x

theorem forward_order (fit : b.Fits p q x) : p.1+p.2 < q.1+q.2 := by
  rcases fit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,rfl,_⟩ <;>
    simp [eastOf,southOf,source,elbow] <;> omega

theorem divider_order (u : Post) : u.cut.low.1 + u.cut.low.2 < u.cut.high.1 + u.cut.high.2 := by
  unfold Divider.high
  cases u.cut.axis <;> simp [eastOf,southOf] <;> omega

theorem Post.Internal.left (h : u.Internal b)
    (hit : b.Close u.cut.low x (4*b.R)) :
    far_side (u.frame b x) ↔ false = u.z := by
  have lo : (u.point b x).1 ≤ -1 := by
    unfold Internal at h
    cases i : u.cut.axis <;>
      simp [Scale.Close,point,anchor,i,along] at hit ⊢ <;> omega
  cases z : u.z <;> simp [frame,z,far_side,middle] <;> omega

theorem Post.Internal.right (h : u.Internal b)
    (hit : b.Close u.cut.high x (4*b.R)) :
    far_side (u.frame b x) ↔ true = u.z := by
  have lo : 2 ≤ (u.point b x).1 := by
    unfold Internal at h
    cases i : u.cut.axis <;>
      simp [Scale.Close,point,anchor,i,along,Divider.high,eastOf,southOf,Scale.row_next]
        at hit ⊢ <;> omega
  cases z : u.z <;> simp [frame,z,far_side,middle] <;> omega

theorem half_at_end (part : Divides a j u.cut) (inside : u.Internal b)
    (wire : a.At p q j) (fit : b.Fits p q x) (endp : r = p ∨ r = q)
    (hit : b.Close r x (4*b.R)) :
    u.Half b p q x ↔ u.cut.side r = u.z := by
  unfold Post.Half
  split
  · next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      rcases endp with rfl | rfl
      · rw [part.left]
        exact inside.left hit
      rw [part.right]
      exact inside.right hit
  · next no =>
      rcases part.same _ _ wire with same | eq | ⟨rfl,rfl⟩
      · rcases endp with rfl | rfl <;> simp [same]
      · exact False.elim (no eq)
      have fwd := forward_order fit
      have rev := divider_order u
      omega


theorem Post.Far.wanted (far : u.Far a d b j x) (part : Divides a j u.cut)
    (inside : u.Internal b) (real : a.real v) (near : b.Close (a.fork v).pos x (4*b.R)) :
    v = u.Wanted := by
  obtain ⟨_,p,q,wire,fit,tag⟩ := far
  have sc := b.thick
  have ends := fit.pin (near.mono (by omega))
  have side := (half_at_end part inside wire fit ends near).mp tag
  obtain ⟨t,join⟩ := end_at wire ends
  exact (part.endId v real t join).trans (congrArg u.cut.endId side)

theorem Post.Far.contact (far : u.Far a d b j y) (part : Divides a j u.cut)
    (inside : u.Internal b) (tx : d.tube x = some j) (away : ¬ u.Far a d b j x)
    (e : Adj x y) (wire : a.At p q j) (fit : b.Fits p q x)
    (mold : p = u.cut.low → q = u.cut.high → u.Section b x) :
    y ∈ (u.bridge b).labels ∧ y ≠ (u.bridge b).g := by
  obtain ⟨_,t,w,join,other,hf⟩ := far
  have not_half : ¬ u.Half b p q x := fun yes => away ⟨tx,p,q,wire,fit,yes⟩
  by_cases same : p = t ∧ q = w
  · obtain ⟨rfl,rfl⟩ := same
    by_cases mid : p = u.cut.low ∧ q = u.cut.high
    · simp only [Half,if_pos mid] at not_half hf
      exact crossing (mold mid.1 mid.2) not_half hf e
    simp only [Half,if_neg mid] at not_half hf
    exact False.elim (not_half hf)
  have thick := b.thick
  obtain ⟨r,first,second,hx,hy⟩ := fit.meet other same (by rw [adj_md e]; omega)
  have side := (half_at_end part inside join other second hy).mp hf
  exact False.elim (not_half ((half_at_end part inside wire fit first hx).mpr side))

theorem Print.bridge (pr : Print a d b) (st : Stock d)
    (part : Divides a j u.cut) (inside : u.Internal b) (active : u.bridge b ∈ d.body)
    (hx : x ∈ (u.bridge b).labels) : u.Far a d b j x := by
  have actual := st.covered _ (RootPlan.body_in active) x hx
  have splice := inside.middle_fits hx
  have fit : b.Fits u.cut.low u.cut.high x := splice.fits
  have owned : d.tube x = some j := by
    cases tx : d.tube x with
    | none => contradiction
    | some k =>
      obtain ⟨p,q,wire,ink⟩ := pr.ink _ _ tx
      have width := b.thick
      obtain ⟨ep,eq⟩ := fit.exclusive (ink.fits pr)
        (fun hit => splice.away (hit.mono (by omega)))
        (fun hit => splice.away (hit.mono (by omega))) (by simp [MD];omega)
      subst p q
      exact congrArg some (pr.drawing.owner _ _ _ _ wire part.wire)
  refine ⟨owned,_,_,part.wire,fit,?_⟩
  rw [Post.Half,if_pos ⟨rfl,rfl⟩]
  exact Or.inl ((u.framed b x).mpr hx)

#print axioms half_at_end
#print axioms Post.Far.wanted
#print axioms Post.Far.contact
#print axioms Print.bridge

end Grid
