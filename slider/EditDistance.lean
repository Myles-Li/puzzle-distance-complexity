-- SPDX-License-Identifier: MIT
import EditRange

/-! 两类拼图共用的直径、等距判定与局部最短路。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {B : Type} {q d k : Nat} {hd : 1≤d} {G : Graph B}
variable {A C D : B} {u v w : Code q d}
variable (T : Chart G q hd)

def Straight (G : Graph B) :=
  ∀ A C, G.ok A → G.ok C → ∃ k, G.differs A C (3*k) ∧ Walk G A C k

def ShortPair (G : Graph B) (A C : B) := ∃ j, j≤2 ∧ Walk G A C j

def Stretch (G : Graph B) (A C : B) :=
  G.ok A ∧ G.ok C ∧ G.differs A C 6 ∧ ¬ShortPair G A C

theorem near_two (a : T.shows u A) (c : T.shows v C)
    (dist : distance u v=2) : ShortPair G A C ↔ Walk G A C 2 := by
  refine ⟨?_,fun p => ⟨_,Nat.le_refl _,p⟩⟩
  rintro ⟨k,lim,p⟩
  have l := (bounds T p a c).1
  rwa [show k=2 by omega] at p

theorem distance_rule (a : T.shows u A) (c : T.shows v C)
    (la : G.ok A) (lc : G.ok C) (room : 3≤width q d) :
    Shortest G A C (distance u v) ∨
      (d=1 ∧ distance u v=2 ∧ Stretch G A C ∧ Shortest G A C 4) := by
  by_cases direct_path : Walk G A C (distance u v)
  · exact .inl ⟨direct_path,fun _ p => (bounds T p a c).1⟩
  have small : ¬3≤distance u v := fun h => direct_path (direct T a c la lc h)
  have nz : distance u v≠0 := by
    intro e
    apply direct_path
    rw [e]
    exact .zero la lc ((T.metric a c _).mpr (by rw [e,Nat.mul_zero]))
  have ne : distance u v≠1 := by
    intro e
    apply direct_path
    rw [e]
    exact next_on T (start_on T a la) a c e lc
  have dist : distance u v=2 := by omega
  rw [dist] at direct_path
  obtain ⟨p,once⟩ := around T a c la lc room dist direct_path
  refine .inr ⟨once,dist,⟨la,lc,(T.metric a c _).mpr (by omega),
    fun h => direct_path ((near_two T a c dist).mp h)⟩,p,?_⟩
  intro j e
  have t := bounds T e a c
  have n : j≠2 := fun h => direct_path (h ▸ e)
  omega

theorem geometry (room : 3≤width q d) (a : T.shows (zeros _) A) (c : T.shows (ones _) C) :
    Shortest G A C (width q d) ∧
    ∀ X Y, G.ok X → G.ok Y → ∃ t k, G.differs X Y (3*t) ∧ Shortest G X Y k ∧
      k≤width q d ∧ (k=t ∨ (d=1 ∧ t=2 ∧ k=4 ∧ Stretch G X Y)) := by
  have gap : distance (zeros (width q d)) (ones _)=width q d := opposite _
  have off (b : Bool) : ¬Matched hd (fun _ : Fin (width q d) => b) := by
    intro h
    have z := central d (read hd (fun _ : Fin (width q d) => b)) b
    rw [←show (fun _ : Fin (width q d) => b)=_ from h,ham_refl] at z
    rw [size_width,Nat.mul_assoc] at room
    omega
  have p := direct T a c (T.free a (off false)) (T.free c (off true)) (by omega)
  rw [gap] at p
  refine ⟨⟨p,fun _ e => gap ▸ (bounds T e a c).1⟩,?_⟩
  intro X Y l m
  obtain ⟨u,x⟩ := T.covers X l
  obtain ⟨v,y⟩ := T.covers Y m
  rcases distance_rule T x y l m room with h|⟨once,e,s,h⟩
  · exact ⟨_,_,(T.metric x y _).mpr rfl,h,ham_upper _ _,.inl rfl⟩
  have big : 4≤width q d := by unfold width at *; omega
  exact ⟨_,_,(T.metric x y _).mpr rfl,h,big,.inr ⟨once,e,rfl,s⟩⟩

theorem isometric (T : Chart G q hd) (room : 3≤width q d) :
    Straight G ↔ ¬∃ A C, Stretch G A C := by
  constructor
  · rintro all ⟨X,Y,l,m,s,blocked⟩
    obtain ⟨u,x⟩ := T.covers X l
    obtain ⟨v,y⟩ := T.covers Y m
    obtain ⟨k,num,p⟩ := all X Y l m
    have b := (T.metric x y _).mp s
    have z := (T.metric x y _).mp num
    exact blocked ⟨k,by omega,p⟩
  intro no X Y l m
  obtain ⟨u,x⟩ := T.covers X l
  obtain ⟨v,y⟩ := T.covers Y m
  rcases distance_rule T x y l m room with h|⟨_,_,s,_⟩
  · exact ⟨_,(T.metric x y _).mpr rfl,h.1⟩
  exact (no ⟨_,_,s⟩).elim

#print axioms distance_rule
#print axioms geometry
#print axioms isometric

end Grid.Duo.Middle.Edition
