-- 两套同长逻辑线路。两轴都跳过交点，角色一把源端置于竖线、终端置于横线。
import sparse.CrossReal
import sparse.MeshFlight
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}


def horizontal (u : Bool) (l : Nat) := if l%4<2 then u else !u

noncomputable def point (p : Plane k b) (u : Bool) (i : Nat) : Cell :=
  let D := k*(b-4)
  let l := lane D i
  if horizontal u l then
    (startRow p.h (l/4) (l%4),place p.v (offset D i))
  else (place p.h (offset D i),startRow p.v (l/4) (l%4))

theorem point_in (p : Plane k b) (u : Bool) (li : 0<i) (hi : i≤thinSize k b) :
    inside (k*b) (point p u i) := by
  have h := lane_ids li hi
  rw [lane_vec] at h
  simp only [point]
  split
  · exact ⟨p.h.w_inside h.1 h.2.1,p.v.inside h.2.2.1⟩
  exact ⟨p.h.inside h.2.2.1,p.v.w_inside h.1 h.2.1⟩

theorem point_free (q : Mesh k b R s) (cv : Covered R s p)
    (u : Bool) (li : 0<i) (hi : i≤thinSize k b) :
    clearSquare k b R s (point p u i) := by
  have h := lane_ids li hi
  rw [lane_vec] at h
  simp only [point]
  split
  · exact fun g => q.off (cv.1.trace h.1 h.2.1) g.1
  exact fun g => q.off (cv.2.trace h.1 h.2.1) g.2

theorem point_cost (p f : Plane k b) (u : Bool) (i : Nat) :
    dist (point p u i) (point f u i)≤b+4 := by
  let l := lane (k*(b-4)) i
  have s : l%4<4 := by omega
  have x := stable p.v f.v (offset (k*(b-4)) i)
  have y := stable p.h f.h (offset (k*(b-4)) i)
  have a := shifted p.h f.h (l/4) s
  have c := shifted p.v f.v (l/4) s
  dsimp only [l] at a c
  simp only [point]
  split <;> simp only [dist] <;>omega

theorem side_one (e : horizontal u l=horizontal v l) : u=v := by
  unfold horizontal at e
  cases u <;> cases v <;> split at e <;> first | rfl | contradiction

theorem point_one (li : 0<i) (hi : i≤thinSize k b) (lj : 0<j) (hj : j≤thinSize k b)
    (e : point p u i=point p v j) : i=j ∧ u=v := by
  let D := k*(b-4)
  have ai : lane D i%4<4 := by omega
  have aj : lane D j%4<4 := by omega
  have same (a : lane D i/4=lane D j/4) (b' : lane D i%4=lane D j%4)
      (c : offset D i=offset D j) : i=j := by
    apply lane_one li lj hi hj
    rw [lane_vec,lane_vec]
    exact Prod.ext a (Prod.ext b' c)
  simp only [point] at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e
  · rename_i a c
    obtain ⟨x,y⟩ := p.h.wire_unique ai aj e.1
    have eq := same x y (p.v.inject e.2)
    subst j
    exact ⟨rfl,side_one (a.trans c.symm)⟩
  · exact False.elim (p.h.avoid _ _ ai e.1.symm)
  · exact False.elim (p.h.avoid _ _ aj e.1)
  rename_i a c
  obtain ⟨x,y⟩ := p.v.wire_unique ai aj e.2
  have eq := same x y (p.h.inject e.1)
  subst j
  refine ⟨rfl,side_one (l:=lane D i) ?_⟩
  cases u <;> cases v <;> simp [horizontal] at a c ⊢ <;>omega

#print axioms point_one
end Rated.Mixed

