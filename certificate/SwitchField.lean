-- SPDX-License-Identifier: MIT
-- 从一条已标记的粗边切成两半。该边的两段退到座位，桥与叶只用中间预留窗口。
import Axis
import ShiftTips

namespace Upper.Forge
open TileCharge Lattice
open Grid (Kit Post Lane Scale)
open Physical (coord along across)
open Corner (flip flip_flip)

variable {r : Kit} {n j : Nat} {b i : Bool} {u : Post} {e : Segment} {x p : Cell}

theorem cut_origin (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    Run r j b (Segment.selected u) (flip u.cut.axis (Diagonal.seat (u.anchor r.size) b)) := by
  have k := (h.marks _ _ tag).2.2.1

  cases b
  · have eq : atLine r (Segment.selected u) (rear r j false (Segment.selected u)) =
        flip u.cut.axis (Diagonal.seat (u.anchor r.size) false) := by
      simp [atLine,rear,tag,selected,baseX,baseY,Segment.selected,Diagonal.seat,Diagonal.atC,
        Post.anchor,k,Corner.flip]
      congr 1 <;> omega
    rw [← eq]
    exact (endpoints h _ _ _).2
  · have eq : atLine r (Segment.selected u) (front r j true (Segment.selected u)) =
        flip u.cut.axis (Diagonal.seat (u.anchor r.size) true) := by
      simp [atLine,front,tag,selected,baseX,baseY,Segment.selected,Diagonal.seat,Diagonal.atC,
        Post.anchor,k,Corner.flip]
      congr 1 <;> omega
    rw [← eq]
    exact (endpoints h _ _ _).1

theorem cap_member (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    reflect u.cut.axis (Field r j b) (Diagonal.seat (u.anchor r.size) b) :=
  ⟨Segment.selected u,⟨(h.marks _ _ tag).2.1.wire,by rw [tag,remainder]; exact Or.inl rfl⟩,
    cut_origin h tag b⟩

theorem half_connected (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    Lattice.Connected (Field r j b) := by
  let s := Field r j b
  let pin := flip u.cut.axis (Diagonal.seat (u.anchor r.size) b)
  have fromPin (P : Set) (go : Flood s P) (seen : P pin) :
      ∀ p, s p → P p := fill_half h tag go (cut_origin h tag b) seen
  rintro P ⟨p,hp,seed⟩ cl
  have inlet : P pin := by
    apply Classical.byContradiction
    intro no
    have reject : Flood s (fun q => ¬ P q) := by
      intro y hy bad d hz hv
      apply bad
      have k := cl _ hz hv d.opp
      rw [back] at k
      exact k hy
    exact fromPin _ reject no _ hp seed
  exact fromPin _ cl inlet

theorem side_bound (h : Spec r n) (tag : r.post j = some u)
    (path : Run r j b (Segment.selected u) p) (big : Pipe.Big p x) :
    if b then 6 ≤ (u.point r.size x).1 else (u.point r.size x).1 ≤ -3 := by
  have atStep := (h.marks _ _ tag).2.2.1
  have pos := (big_dir u.cut.axis _ _).mp big
  obtain ⟨_,_,frontB,rearB⟩ := path
  cases b
  · simp [rear,selected,tag,baseX,Segment.selected] at rearB
    simp [Post.point,Post.anchor,atStep]
    omega
  · simp [front,selected,tag,baseX,Segment.selected] at frontB
    simp [Post.point,Post.anchor,atStep]
    omega

theorem side_section (h : Spec r n) (tag : r.post j = some u)
    (path : Run r j b (Segment.selected u) p) (big : Pipe.Big p x) : u.Section r.size x := by
  have sb := side_bound h tag path big
  cases b <;> simp only [Grid.Post.Section,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem field_stamp (h : Spec r n) (loc : Foot (Field r j b) x) : r.raw.Stamped j x := by
  obtain ⟨p,⟨e,⟨wire,_⟩,path⟩,big⟩ := loc
  refine ⟨_,_,wire,.line (path.lane h big),?_⟩
  intro u tag a c
  have eq : e = Segment.selected u := Segment.same a c
  subst e
  exact side_section h tag path big

theorem half_iff (h : Spec r n) (tag : r.post j = some u) (onb : Enables r j b e)
    (path : Run r j b e p) (big : Pipe.Big p x) :
    u.Half r.size e.low e.high x ↔ b = u.z := by
  by_cases eq : e = Segment.selected u
  · subst e
    have sb := side_bound h tag path big
    rw [Post.Half,if_pos (by exact ⟨rfl,rfl⟩)]
    cases b <;> cases z : u.z <;>
      simp [Post.frame,z,Physical.far_side,Physical.middle] at sb ⊢ <;> omega
  · have sign := onb.2
    rw [tag,remainder] at sign
    rw [Post.Half,if_neg (fun a => eq (Segment.same a.1 a.2)),sign.resolve_left eq]

theorem halves_disjoint (h : Spec r n) (tag : r.post j = some u) (x : Cell)
    (l : Foot (Field r j false) x) (d : Foot (Field r j true) x) : False := by
  obtain ⟨p,⟨e,le,pl⟩,bl⟩ := l
  obtain ⟨q,⟨f,ri,pr⟩,br⟩ := d
  have left := half_iff h tag le pl bl
  have right := half_iff h tag ri pr br
  have eq : u.Half r.size e.low e.high x ↔ u.Half r.size f.low f.high x := by
    by_cases same : e.low = f.low ∧ e.high = f.high
    · rw [same.1,same.2]
    have a : r.size.Fits e.low e.high x := (pl.lane h bl).fits
    have c : r.size.Fits f.low f.high x := (pr.lane h br).fits
    have width := r.size.thick
    obtain ⟨v,ve,vf,vx,vy⟩ := a.meet c same (by simp [MD]; omega)
    have split := (h.marks _ _ tag).2.1
    rw [Grid.half_at_end split (h.internal tag) le.1 a ve vx,
      Grid.half_at_end split (h.internal tag) ri.1 c vf vy]
  rw [left,right] at eq
  cases u.z <;> simp_all

theorem cavity_splice (h : Spec r n) (tag : r.post j = some u)
    (loc : Diagonal.corridor (u.anchor r.size) (flip u.cut.axis x)) :
    Grid.Splice r.size u.cut.axis u.cut.low x := by
  have bounds := h.internal tag
  unfold Post.Internal at bounds
  simp only [Diagonal.corridor,Post.anchor,(flip_along _ _).1,(flip_along _ _).2] at loc
  unfold Grid.Splice Scale.Line
  omega

theorem cavity_empty (h : Spec r n) (tag : r.post j = some u) (b : Bool) (x : Cell)
    (field : Foot (Field r j b) x) : ¬ Diagonal.corridor (u.anchor r.size) (flip u.cut.axis x) := by
  intro loc
  obtain ⟨p,⟨e,_,path⟩,big⟩ := field
  have inner := cavity_splice h tag loc
  have out₁ : ¬ r.size.Close u.cut.low x (3*r.size.R) := by
    intro close
    exact inner.away (close.mono (by have := r.size.thick; omega))
  have out₂ : ¬ r.size.Close u.cut.high x (3*r.size.R) := by
    intro close
    exact inner.away (close.mono (by have := r.size.thick; omega))
  have c : r.size.Fits u.cut.low u.cut.high x := inner.fits
  have a : r.size.Fits e.low e.high x := (path.lane h big).fits
  have eq := c.exclusive a out₁ out₂ (by simp [MD]; have := r.size.thick; omega)
  have same : e = Segment.selected u := Segment.same eq.1.symm eq.2.symm
  subst e
  have side := side_bound h tag path big
  simp only [Diagonal.corridor,(flip_along _ _).1] at loc
  cases b <;> simp [Post.point] at side <;> omega

#print axioms halves_disjoint
#print axioms cavity_empty

-- MARKER
end Upper.Forge
