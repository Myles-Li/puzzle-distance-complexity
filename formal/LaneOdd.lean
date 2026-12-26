-- SPDX-License-Identifier: MIT
import LaneBase
/-!
空格沿直线走奇数步，借相邻一线回扫，得到起点和终点的净换位。
每个局部调整均以真实相邻滑步实现。正向一趟与反向一趟都只需线性长度。
-/
namespace SlideCore
namespace Lane

variable {n m k l : Nat} {x y : R}

def Loop (n : Nat) (s : Cell) (f : Board → Board) (k : Nat) :=
  ∀ B, Run n B (f B) s s k

theorem via {s t : Cell} {f : Board → Board}
    (hs : inside n s) (ht : inside n t) (e : dist s t = 1)
    (comm : ∀ B, swap s t (f B) = f (swap s t B)) (inner : Loop n t f k) :
    Loop n s f (k+2) := by
  intro B
  have h := (Run.single B hs ht e).trans (inner (swap s t B))
  have hr := (Run.single (f B) hs ht e).reverse
  rw [comm] at hr
  exact (h.trans hr).weaken (by omega)

theorem away_comm {a b c d : Cell} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (B : Board) :
    swap a b (swap c d B) = swap c d (swap a b B) := by
  have ca := Ne.symm ac
  have da := Ne.symm ad
  have cb := Ne.symm bc
  have db := Ne.symm bd
  funext p
  by_cases ap : p = a
  · subst p; simp (disch := assumption) only [sw_left,sw_away]
  by_cases bp : p = b
  · subst p; simp (disch := assumption) only [sw_right,sw_away]
  by_cases cp : p = c
  · subst p; simp (disch := assumption) only [sw_left,sw_away]
  by_cases dp : p = d
  · subst p; simp (disch := assumption) only [sw_right,sw_away]
  simp (disch := assumption) only [sw_away]

-- 正向移动把 x i 处的空格依次移到 x (i+1)。
def go (x : R) : Nat → Board → Board
  | 0, B => B
  | i+1,B => swap (x i) (x (i+1)) (go x i B)

-- 把第 2k 处移到最前面，其余 [0,2k) 顺移一格。
def wheel (x : R) : Nat → Board → Board
  | 0, B => B
  | k+1,B => wheel x k (rot3 (x (2*k)) (x (2*k+1)) (x (2*k+2)) B)

theorem wheel_comm {a b : Cell}
    (ha : ∀ i, i ≤ 2*k → a ≠ x i) (hb : ∀ i, i ≤ 2*k → b ≠ x i) (B : Board) :
    swap a b (wheel x k B) = wheel x k (swap a b B) := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    simp only [wheel,rot3]
    rw [ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega))]
    rw [away_comm (ha (2*k) (by omega)) (ha (2*k+1) (by omega))
        (hb (2*k) (by omega)) (hb (2*k+1) (by omega)),
      away_comm (ha (2*k+1) (by omega)) (ha (2*k+2) (by omega))
        (hb (2*k+1) (by omega)) (hb (2*k+2) (by omega))]

theorem Pair.go_run (g : Pair n m x y) (B : Board) :
    Run n B (go x m B) (x 0) (x m) m := by
  induction m with
  | zero => exact .stop (g.up _ (by omega))
  | succ m ih =>
    exact (ih (g.short (by omega))).trans
      (Run.single _ (g.up _ (by omega)) (g.up _ (by omega)) (g.edge m (by omega)))

theorem Pair.wheel_run (g : Pair n (2*k+1) x y) :
    Loop n (y (2*k+1)) (wheel x k) (20*k) := by
  induction k with
  | zero => exact fun _ => .stop (g.down _ (by decide))
  | succ k ih =>
    have inner := ih (g.short (by omega))
    have both : Loop n (y (2*k+1)) (wheel x (k+1)) (16+20*k) :=
      fun B => (g.turn B (2*k) (by omega)).trans (inner _)
    have right := via (g.down (2*k+2) (by omega)) (g.down (2*k+1) (by omega))
      (by rw [dist_symm]; exact g.lane _ (by omega))
      (wheel_comm (fun i m => Ne.symm (g.diff _ _ (by omega) (by omega)))
        (fun i m => Ne.symm (g.diff _ _ (by omega) (by omega)))) both
    have endp := via (g.down (2*k+3) (by omega)) (g.down (2*k+2) (by omega))
      (by rw [dist_symm]; exact g.lane _ (by omega))
      (wheel_comm (fun i m => Ne.symm (g.diff _ _ (by omega) (by omega)))
        (fun i m => Ne.symm (g.diff _ _ (by omega) (by omega)))) right
    exact fun B => (endp B).weaken (by omega)

theorem go_far {p : Cell} (h : ∀ j, j ≤ m → p ≠ x j) (B : Board) :
    go x m B p = B p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [go,sw_away _ (h m (by omega)) (h _ (by omega))]
    exact ih (fun i e => h i (by omega))

theorem go_last (x : R) (m : Nat) (B : Board) : go x m B (x m) = B (x 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [go,sw_right,ih]

theorem Pair.go_index (g : Pair n m x y) (B : Board) (i : Nat) (h : i < m) :
    go x m B (x i) = B (x (i+1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [go]
    by_cases hi : i = m
    · subst i
      rw [sw_left]
      exact go_far (fun j hj => g.ux (by omega) (by omega) (by omega)) B
    rw [sw_away _ (g.ux (by omega) (by omega) hi) (g.ux (by omega) (by omega) (by omega))]
    exact ih (g.short (by omega)) (by omega)

theorem wheel_far {p : Cell} (h : ∀ j, j ≤ 2*k → p ≠ x j) (B : Board) :
    wheel x k B p = B p := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [wheel,ih (fun j e => h j (by omega)),rot3,sw_away _ (h _ (by omega)) (h _ (by omega)),
        sw_away _ (h _ (by omega)) (h _ (by omega))]

theorem wheel_first (x : R) (k : Nat) (B : Board) :
    wheel x k B (x 0) = B (x (2*k)) := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [wheel,ih,rot3,sw_left,sw_left]
    rfl

theorem Pair.wheel_index (g : Pair n m x y) (hk : 2*k ≤ m) (B : Board) (i : Nat)
    (h : i < 2*k) : wheel x k B (x (i+1)) = B (x i) := by
  induction k generalizing B with
  | zero => omega
  | succ k ih =>
    rw [wheel]
    by_cases a : i < 2*k
    · rw [ih (by omega) _ a,rot3]
      rw [sw_away _ (g.ux (by omega) (by omega) (by omega)) (g.ux (by omega) (by omega) (by omega))]
      exact sw_away _ (g.ux (by omega) (by omega) (by omega)) (g.ux (by omega) (by omega) (by omega))
    rw [wheel_far (fun j hj => g.ux (by omega) (by omega) (by omega)),rot3]
    by_cases z : i = 2*k
    · subst i
      rw [sw_right]
      exact sw_away _ (g.ux (by omega) (by omega) (by omega)) (g.ux (by omega) (by omega) (by omega))
    have z' : i = 2*k+1 := by omega
    subst i
    rw [sw_away _ (g.ux (by omega) (by omega) (by omega)) (g.ux (by omega) (by omega) (by omega)),sw_right]

theorem Pair.combine (g : Pair n (2*k+1) x y) (B : Board) :
    wheel x k (go x (2*k+1) B) = swap (x 0) (x (2*k+1)) B := by
  funext p
  by_cases eq : p = x 0
  · subst p
    rw [wheel_first,g.go_index _ _ (by omega),sw_left]
  by_cases last : p = x (2*k+1)
  · subst p
    rw [wheel_far (fun i h => g.ux (by omega) (by omega) (by omega)),go_last,sw_right]
  rw [sw_away _ eq last]
  by_cases m : ∃ i, i ≤ 2*k ∧ p = x i
  · obtain ⟨i,hi,rfl⟩ := m
    cases i with
    | zero => contradiction
    | succ i =>
      rw [g.wheel_index (by omega) _ i (by omega),g.go_index _ _ (by omega)]
  have far : ∀ i, i ≤ 2*k → p ≠ x i := fun i hi he => m ⟨i,hi,he⟩
  rw [wheel_far far]
  apply go_far
  intro i hi
  by_cases ie : i = 2*k+1
  · exact ie.symm ▸ last
  · exact far i (by omega)

theorem Pair.odd (g : Pair n (2*k+1) x y) (B : Board) :
    Run n B (swap (x 0) (x (2*k+1)) B) (x 0) (x (2*k+1)) (11*(2*k+1)) := by
  have close := via (g.up (2*k+1) (by omega)) (g.down (2*k+1) (by omega))
    (g.across _ (by omega))
    (wheel_comm (fun i m => g.ux (by omega) (by omega) (by omega))
      (fun i m => Ne.symm (g.diff _ _ (by omega) (by omega)))) g.wheel_run
  have h := g.go_run B |>.trans (close _)
  rw [← g.combine]
  exact h.weaken (by omega)

#print axioms Pair.odd
end Lane
end SlideCore

