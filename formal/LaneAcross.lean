-- SPDX-License-Identifier: MIT
import LanePlane
import LaneColor

/-!
相反棋色的任意两格之间，可以只对调起点空格与终点数字。
如果不在同一直线上，就用三次净交换和一个矩形三循环复原两个转角。
-/
namespace SlideCore
namespace Lane

variable {n r c h w i j k l : Nat} {x y z s t : Cell}

def Clear (x y z p : Cell) := p ≠ x ∧ p ≠ y ∧ p ≠ z

theorem hop_via (st : Hop n s t k) (hs : Clear x y z s) (ht : Clear x y z t)
    (inner : Loop n t (rot3 x y z) l) : Loop n s (rot3 x y z) (k+l+k) := by
  intro B
  have h := (st B).trans (inner _)
  have b := (st (rot3 x y z B)).reverse
  have e : swap s t (rot3 x y z B) = rot3 x y z (swap s t B) := by
    unfold rot3
    rw [away_comm hs.1 hs.2.1 ht.1 ht.2.1,away_comm hs.2.1 hs.2.2 ht.2.1 ht.2.2]
  rw [e] at b
  exact h.trans b

theorem square (sz : Hop n s z i) (zy : Hop n z y j)
    (yx : Hop n y x k) (xs : Hop n x s l)
    (here : Clear x y z s) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Loop n s (rot3 x y z) (i+j+k+l) := by
  intro B
  have run := (((sz B).trans (zy _)).trans (yx _)).trans (xs _)
  have sx := here.1
  have sy := here.2.1
  have sn := here.2.2
  have ax := Ne.symm sx
  have ay := Ne.symm sy
  refine Eq.mp (congrArg (fun C => Run n B C s s (i+j+k+l)) ?_) run
  funext p
  by_cases es : p = s
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ex : p = x
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ey : p = y
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ez : p = z
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  simp (disch := assumption) only [rot3,sw_away]

theorem corners (xy : Hop n x y i) (yz : Hop n y z j) (zt : Hop n z t k)
    (close : Loop n t (rot3 x y z) l)
    (here : Clear x y z t) (a : x ≠ y) (b : y ≠ z) (d : x ≠ z) :
    Hop n x t (i+j+k+l) := by
  intro B
  have run := (((xy B).trans (yz _)).trans (zt _)).trans (close _)
  have tx := here.1
  have ty := here.2.1
  have tz := here.2.2
  have xt := Ne.symm tx
  have yt := Ne.symm ty
  refine Eq.mp (congrArg (fun C => Run n B C x t (i+j+k+l)) ?_) run
  funext p
  by_cases et : p = t
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ex : p = x
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ey : p = y
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ez : p = z
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  simp (disch := assumption) only [rot3,sw_away]

theorem spare (size : 5 ≤ h) (r a b : Nat) : ∃ u, span r h u ∧ u%2 ≠ a%2 ∧ u ≠ b := by
  unfold span
  by_cases q : r%2 ≠ a%2
  · by_cases p : r = b
    · exact ⟨r+2,by omega⟩
    · exact ⟨r,by omega⟩
  · by_cases p : r+1 = b
    · exact ⟨r+3,by omega⟩
    · exact ⟨r+1,by omega⟩

-- 起点 x=(i,j)，转角 y=(i,b) 和 z=(k,b)，终点 t=(k,l)。
-- 为了从 t 接入第四角 (k,j)，另借一条不同的行 a。
theorem Plane.dogleg (f : Plane n r c h w)
    (pi : span r h i) (pk : span r h k) (pj : span c w j) (pl : span c w l)
    (ik : i%2 ≠ k%2) (jl : j%2 = l%2) :
    Hop n (f.pt i j) (f.pt k l) (88*(h+w)) := by
  by_cases col : j = l
  · subst l
    exact (f.vertical pj pi pk ik).weaken (by omega)
  obtain ⟨a,pa,ak,ai⟩ := spare f.high r k i
  obtain ⟨b,pb,bj,_⟩ := spare f.wide c j j
  have bl : b%2 ≠ l%2 := by omega
  have xy := f.horizontal pi pj pb (Ne.symm bj)
  have yz := f.vertical pb pi pk ik
  have zt := f.horizontal pk pb pl bl
  have dz := f.horizontal pk pj pb (Ne.symm bj)
  have xd := f.vertical pj pi pk ik
  have ca : ∀ u, Clear (f.pt i j) (f.pt i b) (f.pt k b) (f.pt a u) := by
    intro u
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have := f.inj e <;> omega
  have cd : Clear (f.pt i j) (f.pt i b) (f.pt k b) (f.pt k j) := by
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have := f.inj e <;> omega
  have ct : Clear (f.pt i j) (f.pt i b) (f.pt k b) (f.pt k l) := by
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have := f.inj e <;> omega

  have u : f.pt i j ≠ f.pt i b := by intro e; have := f.inj e; omega
  have v : f.pt i b ≠ f.pt k b := by intro e; have := f.inj e; omega
  have q : f.pt i j ≠ f.pt k b := by intro e; have := f.inj e; omega
  have s0 := square dz yz.back xy.back xd cd u v q
  have s1 := hop_via (f.vertical pj pa pk ak) (ca j) cd s0
  have s2 := hop_via (f.horizontal pa pb pj bj) (ca b) (ca j) s1
  have s3 := hop_via (f.horizontal pa pl pb (Ne.symm bl)) (ca l) (ca b) s2
  have s4 := hop_via (f.vertical pl pk pa (Ne.symm ak)) ct (ca l) s3
  exact (corners xy yz zt s4 ct u v q).weaken (by omega)

theorem odd_hop {o : Cell} (g : fits n o h w)
    (ps : within o h w s) (pt : within o h w t) (p : ¬ sameColor s t) :
    Hop n s t (88*(h+w)) := by
  let f := standard g
  have si : span o.1 h s.1 := ⟨ps.1,ps.2.1⟩
  have sj : span o.2 w s.2 := ps.2.2
  have ti : span o.1 h t.1 := ⟨pt.1,pt.2.1⟩
  have tj : span o.2 w t.2 := pt.2.2
  rcases two_axes s t p with ⟨e,d⟩|⟨d,e⟩
  · rw [Nat.add_comm h w]
    exact f.transpose.dogleg sj tj si ti d e
  · exact f.dogleg si ti sj tj d e

#print axioms odd_hop
end Lane
end SlideCore

