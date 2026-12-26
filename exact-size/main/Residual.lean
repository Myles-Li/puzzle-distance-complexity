-- SPDX-License-Identifier: MIT
-- 任意路径在指定步数后截断。已经到达目标的路径，在记录中保留目标。
import CoverSets
namespace Residual
open Coverage
variable {X : Type} {e : X → X → Prop} {x y z : X} {r s j : Nat}

def Within (e : X → X → Prop) (x y : X) (k : Nat) :=
  ∃ t, t ≤ k ∧ Path e x y t

theorem cut (p : Path e x z j) (le : j ≤ r+s) :
    ∃ y, Path e x y (min j r) ∧ Within e y z s := by
  induction p generalizing r with
  | stop x =>
    exact ⟨x, by rw [Nat.min_eq_left (Nat.zero_le _)]; exact .stop x,
      0, Nat.zero_le _, .stop x⟩
  | @step x w z t edge tail ih =>
    cases r with
    | zero => exact ⟨x, by rw [Nat.min_eq_right (Nat.zero_le _)]; exact .stop x,
        t+1, by omega, .step edge tail⟩
    | succ r =>
      obtain ⟨y, u, v⟩ := ih (r:=r) (by omega)
      exact ⟨y, by rw [show min (t+1) (r+1) = min t r + 1 by omega]; exact .step edge u, v⟩

private theorem joinPath {i : Nat} (p : Path e x y j) (q : Path e y z i) :
    Path e x z (j+i) := by
  induction p with
  | stop => rw [Nat.zero_add]; exact q
  | step a _ ih => rw [Nat.succ_add]; exact .step a (ih q)

-- H 表示被允许的中间局面。每个起点可以独立选路。
def Through (ok H : X → Prop) (e : X → X → Prop) (goal : X) (r s : Nat) :=
  ∀ x, ok x → ∃ y, H y ∧ Within e x y r ∧ Within e y goal s

theorem splitIff {ok : X → Prop} {goal : X} :
    (∀ x, ok x → Within e x goal (r+s)) ↔ ∃ H, Through ok H e goal r s := by
  constructor
  · intro h
    refine ⟨fun y => Within e y goal s, ?_⟩
    intro x hx
    obtain ⟨j,l,p⟩ := h x hx
    obtain ⟨y,a,b⟩ := cut p l
    exact ⟨y,b,⟨min j r,by omega,a⟩,b⟩
  rintro ⟨H,h⟩ x hx
  obtain ⟨y,_,⟨j,u,p⟩,i,v,q⟩ := h x hx
  exact ⟨j+i,by omega,joinPath p q⟩

-- 把路线上实际出现的中间局面和目标附近的局面取交集。
theorem unavoidable {ok H : X → Prop} {N b : Nat} {goal : X}
    (many : Many ok N) (symm : Sym e)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ b ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l)
    (plan : Through ok H e goal r s) :
    ∃ l : List X, (∀ y, y ∈ l → H y ∧ Within e y goal s) ∧
      Fresh l ∧ N ≤ l.length * b := by
  apply packSet (H := fun y => H y ∧ Within e y goal s) many symm _ size
  intro x hx
  obtain ⟨y,h,a,c⟩ := plan x hx
  exact ⟨y,⟨h,c⟩,a⟩

-- 无需事先选表。从全局上界本身推出目标附近的局面数。
theorem radius {ok : X → Prop} {N b : Nat} {goal : X}
    (many : Many ok N) (symm : Sym e)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ b ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l)
    (all : ∀ x, ok x → Within e x goal (r+s)) :
    ∃ l : List X, (∀ y, y ∈ l → Within e y goal s) ∧ Fresh l ∧
      N ≤ l.length * b := by
  obtain ⟨_,plan⟩ := splitIff.mp all
  obtain ⟨l,h,f,m⟩ := unavoidable many symm size plan
  exact ⟨l,fun y hy => (h y hy).2,f,m⟩
end Residual
namespace Residual
open Coverage

private theorem start {x y : SlideCore.Board × SlideCore.Cell} {j : Nat}
    (p : Path tileEdge x y j) (he : SlideCore.inside 5 y.2) :
    SlideCore.inside 5 x.2 := by
  cases p with
  | stop => exact he
  | step e _ => exact e.1

-- 一个总步数上界必然蕴含一个关于剩余步数的基数下界。
theorem tiles {s : Nat} (h : SlideCore.Major 5 (20+s)) :
    ∃ l : List (SlideCore.Board × SlideCore.Cell),
       (∀ y, y ∈ l → SlideCore.Run 5 y.1 id y.2 (SlideCore.corner 5) s) ∧
       Fresh l ∧ 70418441877266164 ≤ l.length := by
  have a : ∀ x : SlideCore.Board × SlideCore.Cell, SlideCore.Solvable 5 x.1 x.2 →
       Within tileEdge x (id,SlideCore.corner 5) (20+s) := by
    rintro ⟨A,a⟩ sol
    exact tilePath (h A a sol)
  obtain ⟨l,mem,fresh,low⟩ := radius tileMany tileSym tileBall a
  refine ⟨l,?_,fresh,?_⟩
  · intro y hy
    obtain ⟨k,le,p⟩ := mem y hy
    have inside : SlideCore.inside 5 (SlideCore.corner 5) := ⟨by decide, by decide⟩
    exact (tileRoute p (start p inside)).weaken le
  · rw [show count 25 = 7755605021665492992000000 by decide] at low
    omega

theorem loops {s : Nat} (h : Rect.Bounds 5 5 (10+s)) :
    ∃ l : List (Rect.Board 5 5), (∀ y, y ∈ l → Rect.Short s y) ∧
      Fresh l ∧ 13110813825076 ≤ l.length := by
  have a : ∀ x : Rect.Board 5 5, Rect.Reachable x → Within loopEdge x 1 (10+s) := by
    intro x hx
    obtain ⟨k,le,t⟩ := h x hx
    exact ⟨k,le,loopSolve.mpr t⟩
  obtain ⟨l,mem,fresh,low⟩ := radius loopMany loopSym shiftBall a
  refine ⟨l,?_,fresh,?_⟩
  · intro y hy
    obtain ⟨k,le,p⟩ := mem y hy
    exact ⟨k,le,loopSolve.mp p⟩
  · rw [show count 25 = 7755605021665492992000000 by decide] at low
    omega

-- 即使先为每个起点分别选路，事后才统计到达了哪些局面，界仍成立。
theorem chosenTiles (f : SlideCore.Board × SlideCore.Cell →
    SlideCore.Board × SlideCore.Cell)
    (legal : ∀ A a, SlideCore.Solvable 5 A a →
      SlideCore.Run 5 A (f (A,a)).1 a (f (A,a)).2 20) :
    ∃ l : List (SlideCore.Board × SlideCore.Cell),
      (∀ y, y ∈ l → ∃ A a, SlideCore.Solvable 5 A a ∧ f (A,a) = y) ∧
        Fresh l ∧ 70418441877266164 ≤ l.length := by
  apply tilesSet
  intro A a sol
  exact ⟨f (A,a), ⟨A,a,sol,rfl⟩, legal A a sol⟩

theorem chosenLoops (f : Rect.Board 5 5 → Rect.Board 5 5)
    (legal : ∀ x, Rect.Reachable x → Rect.Short 10 (f x * x.rev)) :
    ∃ l : List (Rect.Board 5 5),
      (∀ y, y ∈ l → ∃ x, Rect.Reachable x ∧ f x = y) ∧
        Fresh l ∧ 13110813825076 ≤ l.length := by
  apply loopsSet
  intro x hx
  exact ⟨f x, ⟨x,hx,rfl⟩, legal x hx⟩

#print axioms chosenTiles
#print axioms chosenLoops
#print axioms cut
#print axioms splitIff
#print axioms unavoidable
#print axioms radius
#print axioms tiles
#print axioms loops
end Residual
