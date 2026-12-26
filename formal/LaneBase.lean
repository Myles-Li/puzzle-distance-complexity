-- SPDX-License-Identifier: MIT
import SlideCore
/-!
两行之间的局部三循环。第一行从左往右记 x,y,z，第二行为 u,v,w。
空格从 v 出发回到 v，第一行变成原来的 z,x,y。这里对任意盘面证明净效果。
-/
namespace SlideCore
namespace Lane

abbrev R := Nat → Cell

structure Pair (n m : Nat) (x y : R) : Prop where
  up : ∀ i, i ≤ m → inside n (x i)
  down : ∀ i, i ≤ m → inside n (y i)
  ux : ∀ {i j}, i ≤ m → j ≤ m → i ≠ j → x i ≠ x j
  dy : ∀ {i j}, i ≤ m → j ≤ m → i ≠ j → y i ≠ y j
  diff : ∀ i j, i ≤ m → j ≤ m → x i ≠ y j
  edge : ∀ i, i < m → dist (x i) (x (i+1)) = 1
  lane : ∀ i, i < m → dist (y i) (y (i+1)) = 1
  across : ∀ i, i ≤ m → dist (x i) (y i) = 1

variable {n m : Nat} {x y : R}

theorem Pair.short (g : Pair n m x y) {k : Nat} (e : k ≤ m) : Pair n k x y :=
  ⟨fun i h => g.up i (Nat.le_trans h e),fun i h => g.down i (Nat.le_trans h e),
    fun {_ _} a b => g.ux (Nat.le_trans a e) (Nat.le_trans b e),
    fun {_ _} a b => g.dy (Nat.le_trans a e) (Nat.le_trans b e),
    fun i j a b => g.diff i j (Nat.le_trans a e) (Nat.le_trans b e),fun i h => g.edge i (Nat.lt_of_lt_of_le h e),
    fun i h => g.lane i (Nat.lt_of_lt_of_le h e),fun i h => g.across i (Nat.le_trans h e)⟩

theorem exch_away {a b p : Cell} (pa : p ≠ a) (pb : p ≠ b) : exchange a b p = p := by
  simp [exchange,pa,pb]

theorem sw_away {a b p : Cell} (B : Board) (pa : p ≠ a) (pb : p ≠ b) :
    swap a b B p = B p := by simp [swap,exch_away pa pb]

@[simp] theorem sw_left (a b : Cell) (B : Board) : swap a b B a = B b := by simp [swap,exchange]
@[simp] theorem sw_right (a b : Cell) (B : Board) : swap a b B b = B a := by
  by_cases e : b = a <;> simp [swap,exchange,e]

-- 循环的定义按读盘顺序给出。
def rot3 (x y z : Cell) (B : Board) := swap x y (swap y z B)

set_option maxHeartbeats 1500000 in
theorem window (x y z u v w : Cell) (B : Board)
    (hx : inside n x)
    (hy : inside n y)
    (hz : inside n z)
    (hu : inside n u)
    (hv : inside n v)
    (hw : inside n w)
    (exy : dist x y = 1)
    (eyz : dist y z = 1)
    (euv : dist u v = 1)
    (evw : dist v w = 1)
    (exu : dist x u = 1)
    (eyv : dist y v = 1)
    (ezw : dist z w = 1)
    (dxy : x ≠ y)
    (dxz : x ≠ z)
    (dxu : x ≠ u)
    (dxv : x ≠ v)
    (dxw : x ≠ w)
    (dyz : y ≠ z)
    (dyu : y ≠ u)
    (dyv : y ≠ v)
    (dyw : y ≠ w)
    (dzu : z ≠ u)
    (dzv : z ≠ v)
    (dzw : z ≠ w)
    (duv : u ≠ v)
    (duw : u ≠ w)
    (dvw : v ≠ w) :
    Run n B (rot3 x y z B) v v 16 := by
  have h1 := Run.single B hv hu (by rw [dist_symm]; exact euv)
  have h2 := h1.trans (Run.single _ hu hx (by rw [dist_symm]; exact exu))
  have h3 := h2.trans (Run.single _ hx hy exy)
  have h4 := h3.trans (Run.single _ hy hz eyz)
  have h5 := h4.trans (Run.single _ hz hw ezw)
  have h6 := h5.trans (Run.single _ hw hv (by rw [dist_symm]; exact evw))
  have h7 := h6.trans (Run.single _ hv hy (by rw [dist_symm]; exact eyv))
  have h8 := h7.trans (Run.single _ hy hx (by rw [dist_symm]; exact exy))
  have h9 := h8.trans (Run.single _ hx hu exu)
  have h10 := h9.trans (Run.single _ hu hv euv)
  have h11 := h10.trans (Run.single _ hv hw evw)
  have h12 := h11.trans (Run.single _ hw hz (by rw [dist_symm]; exact ezw))
  have h13 := h12.trans (Run.single _ hz hy (by rw [dist_symm]; exact eyz))
  have h14 := h13.trans (Run.single _ hy hx (by rw [dist_symm]; exact exy))
  have h15 := h14.trans (Run.single _ hx hu exu)
  have h16 := h15.trans (Run.single _ hu hv euv)
  have dyx := Ne.symm dxy
  have dzx := Ne.symm dxz
  have dux := Ne.symm dxu
  have dvx := Ne.symm dxv
  have dwx := Ne.symm dxw
  have dzy := Ne.symm dyz
  have duy := Ne.symm dyu
  have dvy := Ne.symm dyv
  have dwy := Ne.symm dyw
  have duz := Ne.symm dzu
  have dvz := Ne.symm dzv
  have dvu := Ne.symm duv
  have dwu := Ne.symm duw
  have dwv := Ne.symm dvw
  refine Eq.mp (congrArg (fun C => Run n B C v v 16) ?_) h16
  funext p
  by_cases hxp : p = x
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases hyp : p = y
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases hzp : p = z
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases hup : p = u
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases hvp : p = v
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  by_cases hwp : p = w
  · subst p; simp (disch := assumption) only [rot3,sw_left,sw_right,sw_away]
  simp (disch := assumption) only [rot3,sw_away]

theorem Pair.turn (g : Pair n m x y) (B : Board) (i : Nat) (him : i+2 ≤ m) :
    Run n B (rot3 (x i) (x (i+1)) (x (i+2)) B) (y (i+1)) (y (i+1)) 16 := by
  apply window (x i) (x (i+1)) (x (i+2)) (y i) (y (i+1)) (y (i+2))
  all_goals
    first
    | exact g.up _ (by omega)
    | exact g.down _ (by omega)
    | exact g.edge _ (by omega)
    | exact g.lane _ (by omega)
    | exact g.across _ (by omega)
    | exact g.ux (by omega) (by omega) (by omega)
    | exact g.dy (by omega) (by omega) (by omega)
    | exact g.diff _ _ (by omega) (by omega)

end Lane
end SlideCore

