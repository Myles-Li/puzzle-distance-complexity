-- SPDX-License-Identifier: MIT
import EditSquare

/-!
三个等价的条件：便宜层不等距，存在一对拉长的补全，
存在相距二的两个缺点。由对角线互换恢复两类无序点对。
-/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {B : Type} {q d k : Nat} {hd : 1≤d} {G : Graph B}
variable {A C D : B} {u v w : Code q d}
variable (T : Chart G q hd)

def Missing (u : Code q d) := ∀ A, T.shows u A → ¬G.ok A

theorem bad_center (h : Missing T u) : Matched hd u := by
  obtain ⟨X,p⟩ := T.exists_at u
  exact Classical.byContradiction (fun no => h X p (T.free p no))

theorem deleted (a : T.shows u A) (c : T.shows v C)
    (s : Stretch G A C) (b : Common u v w) : Missing T w := by
  intro D h low
  exact s.2.2.2 ⟨_,Nat.le_refl _,via T a c s.1 s.2.1 b.1 b.2 h low⟩

theorem across_stretch {x y : Code q d} (a : T.shows x A) (c : T.shows y C)
    (square : Across u v x y) (l : Missing T u) (r : Missing T v) : Stretch G A C := by
  have bad := bad_center T l
  have safe (z) (D) (s : T.shows z D) (near : Common u v z) : G.ok D := by
    apply T.free s
    intro m
    have diff : u≠z := fun h => by have j := near.1; rw [h,ham_refl] at j; omega
    have lb := apart hd bad m diff
    have hi := near.1
    omega
  have eq := square.2.1
  refine ⟨safe _ _ a square.2.2.1,safe _ _ c square.2.2.2,
    (T.metric a c _).mpr (by omega),?_⟩
  intro small
  obtain ⟨w,D,j,k,s,low⟩ := has_middle T a c eq ((near_two T a c eq).mp small)
  rcases opposite_only square.other (show Common x y w from ⟨j,k⟩) with e|e
  · exact l D (e ▸ s) low
  exact r D (e ▸ s) low

theorem diagonals (a : T.shows u A) (c : T.shows v C) :
    Stretch G A C ↔ ∃ x y, Across u v x y ∧ Missing T x ∧ Missing T y := by
  constructor
  · intro s
    have num := (T.metric a c _).mp s.2.2.1
    obtain ⟨x,y,z⟩ := opposite_exists (show distance u v=2 by omega)
    exact ⟨x,y,z,deleted T a c s z.2.2.1,deleted T a c s z.2.2.2⟩
  rintro ⟨_,_,z,l,r⟩
  exact across_stretch T a c z.other l r

theorem criterion (room : 3≤width q d) :
    Straight G ↔ ¬∃ u v, distance u v=2 ∧ Missing T u ∧ Missing T v := by
  rw [isometric T room]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨A,C,s⟩
    obtain ⟨_,a⟩ := T.covers A s.1
    obtain ⟨_,c⟩ := T.covers C s.2.1
    obtain ⟨_,_,z,p⟩ := (diagonals T a c).mp s
    exact ⟨_,_,z.2.1,p⟩
  rintro ⟨u,v,dis,l,r⟩
  obtain ⟨x,y,z⟩ := opposite_exists dis
  obtain ⟨A,a⟩ := T.exists_at x
  obtain ⟨C,c⟩ := T.exists_at y
  exact ⟨A,C,across_stretch T a c z l r⟩

#print axioms diagonals
#print axioms criterion

end Grid.Duo.Middle.Edition
