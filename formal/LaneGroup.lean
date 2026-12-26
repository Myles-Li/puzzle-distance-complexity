-- SPDX-License-Identifier: MIT
import LaneAcross
/-!
由全部异色格的空格净交换得到任意三循环。
把矩形里的两种棋色分别当作二部图的一侧。经过四条边后，空格回原位。
-/
namespace SlideCore
namespace Lane

variable {n h w i j : Nat} {o s x y z a b u : Cell}

theorem rotate (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (B : Board) :
    rot3 x y z B = rot3 y z x B := by
  have a := Ne.symm xy
  funext p
  by_cases ex : p = x
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ey : p = y
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases ez : p = z
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  simp (disch := assumption) only [rot3,sw_away]

theorem spin (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (run : Loop n s (rot3 y z x) i) : Loop n s (rot3 x y z) i := by
  intro B
  rw [rotate xy xz yz]
  exact run B

theorem turn (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (run : Loop n s (rot3 z x y) i) : Loop n s (rot3 x y z) i :=
  spin xy xz yz (spin yz (Ne.symm xy) (Ne.symm xz) run)

theorem divide (r : Cell) (first : Loop n s (rot3 r y z) i)
    (second : Loop n s (rot3 x y r) j) :
    Loop n s (rot3 x y z) (i+j) := by
  intro B
  have h := (first B).trans (second _)
  unfold rot3 at h
  rw [swap_comm r y,swap_twice] at h
  exact h

theorem pad {f : Board → Board} (hi : Loop n s f i) (e : i ≤ j) : Loop n s f j :=
  fun B => (hi B).weaken e

theorem fresh (g : fits n o h w) (p : Cell) (hp : within o h w p) (t : Nat) (e : t < 2) :
    ∃ r, within o h w r ∧ r ≠ p ∧ color r = t := by
  obtain ⟨j,sc,bj,dj⟩ := spare g.2.1 o.2 (p.1+t+1) p.2
  refine ⟨(p.1,j),⟨hp.1,hp.2.1,sc⟩,?_,?_⟩
  · exact fun eq => dj (congrArg Prod.snd eq)
  · change (p.1+j)%2 = t
    omega

structure Triple (o : Cell) (h w : Nat) (s x y z : Cell) : Prop where
  hs : within o h w s
  hx : within o h w x
  hy : within o h w y
  hz : within o h w z
  cs : Clear x y z s
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

theorem Triple.roll (T : Triple o h w s x y z) : Triple o h w s y z x :=
  ⟨T.hs,T.hy,T.hz,T.hx,⟨T.cs.2.1,T.cs.2.2,T.cs.1⟩,T.yz,Ne.symm T.xy,Ne.symm T.xz⟩

theorem Triple.replace (T : Triple o h w s x y z) (hu : within o h w u)
    (su : s ≠ u) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) :
    Triple o h w s u y z ∧ Triple o h w s x y u :=
  ⟨⟨T.hs,hu,T.hy,T.hz,⟨su,T.cs.2⟩,uy,uz,T.yz⟩,
    ⟨T.hs,T.hx,T.hy,hu,⟨T.cs.1,T.cs.2.1,su⟩,T.xy,Ne.symm ux,Ne.symm uy⟩⟩

theorem cdiff (p : color x ≠ color y) : x ≠ y :=
  fun e => p (congrArg color e)

theorem codd (q : color x ≠ color y) : ¬ sameColor x y :=
  fun e => q ((same_iff _ _).mp e)

theorem Triple.base (T : Triple o h w s x y z) (g : fits n o h w)
    (px : color s ≠ color x) (py : color s = color y) (pz : color s ≠ color z) :
    Loop n s (rot3 x y z) (352*(h+w)) := by
  have sz := odd_hop g T.hs T.hz (codd pz)
  have zy := odd_hop g T.hz T.hy (codd (by rw [← py]; exact Ne.symm pz))
  have yx := odd_hop g T.hy T.hx (codd (by rw [← py]; exact px))
  have xs := odd_hop g T.hx T.hs (codd (Ne.symm px))
  exact pad (square sz zy yx xs T.cs T.xy T.yz T.xz) (by simp only [← Nat.add_mul]; exact Nat.le_refl _)

-- 两个端点同空格同色，中间点异色。
theorem Triple.one (T : Triple o h w s x y z) (g : fits n o h w)
    (px : color s = color x) (py : color s ≠ color y) (pz : color s = color z) :
    Loop n s (rot3 x y z) (704*(h+w)) := by
  obtain ⟨u,hu,uy,c⟩ := fresh g y T.hy (color y) (color_lt y)
  have su : color s ≠ color u := by rw [c]; exact py
  obtain ⟨U,V⟩ := T.replace hu (cdiff su) (cdiff (by rw [← px]; exact Ne.symm su))
    uy (cdiff (by rw [← pz]; exact Ne.symm su))
  have left := spin U.xy U.xz U.yz (U.roll.base g py pz su)
  have right := turn V.xy V.xz V.yz (V.roll.roll.base g su px py)
  exact pad (divide u left right) (by rw [← Nat.add_mul]; exact Nat.le_refl _)

-- 三个点都与空格异色。
theorem Triple.three (T : Triple o h w s x y z) (g : fits n o h w)
    (px : color s ≠ color x) (py : color s ≠ color y) (pz : color s ≠ color z) :
    Loop n s (rot3 x y z) (704*(h+w)) := by
  obtain ⟨u,hu,us,c⟩ := fresh g s T.hs (color s) (color_lt s)
  obtain ⟨U,V⟩ := T.replace hu (Ne.symm us) (cdiff (by rw [c]; exact px))
    (cdiff (by rw [c]; exact py)) (cdiff (by rw [c]; exact pz))
  have left := turn U.xy U.xz U.yz (U.roll.roll.base g pz c.symm py)
  have right := spin V.xy V.xz V.yz (V.roll.base g py c.symm px)
  exact pad (divide u left right) (by rw [← Nat.add_mul]; exact Nat.le_refl _)

theorem Triple.zero (T : Triple o h w s x y z) (g : fits n o h w)
    (px : color s = color x) (py : color s = color y) (pz : color s = color z) :
    Loop n s (rot3 x y z) (1408*(h+w)) := by
  have two := color_lt s
  obtain ⟨u,hu,us,c⟩ := fresh g s T.hs (1-color s) (by omega)
  have su : color s ≠ color u := by omega
  obtain ⟨U,V⟩ := T.replace hu (Ne.symm us) (cdiff (by rw [← px]; exact Ne.symm su))
    (cdiff (by rw [← py]; exact Ne.symm su)) (cdiff (by rw [← pz]; exact Ne.symm su))
  have left := turn U.xy U.xz U.yz (U.roll.roll.one g pz su py)
  have right := spin V.xy V.xz V.yz (V.roll.one g py su px)
  exact pad (divide u left right) (by rw [← Nat.add_mul]; exact Nat.le_refl _)

theorem Triple.tricycle (T : Triple o h w s x y z) (g : fits n o h w) :
    Loop n s (rot3 x y z) (1408*(h+w)) := by
  have p : 352*(h+w) ≤ 1408*(h+w) := Nat.mul_le_mul_right _ (by decide)
  have q : 704*(h+w) ≤ 1408*(h+w) := Nat.mul_le_mul_right _ (by decide)
  by_cases a : color s = color x <;> by_cases b : color s = color y <;>
    by_cases c : color s = color z
  · exact T.zero g a b c
  · exact pad (spin T.xy T.xz T.yz (T.roll.one g b c a)) q
  · exact pad (T.one g a b c) q
  · exact pad (turn T.xy T.xz T.yz (T.roll.roll.base g c a b)) p
  · exact pad (turn T.xy T.xz T.yz (T.roll.roll.one g c a b)) q
  · exact pad (T.base g a b c) p
  · exact pad (spin T.xy T.xz T.yz (T.roll.base g b c a)) p
  · exact pad (T.three g a b c) q

#print axioms Triple.tricycle
end Lane
end SlideCore

