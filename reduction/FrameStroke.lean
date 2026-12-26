-- SPDX-License-Identifier: MIT
import RibbonPath
import FrameZone

/-! 整数折线由三段首尾拼合。相邻段只许共享连接点。
    每条实际边至少两步，保证单位边的归属可由严格内点反推。 -/
namespace RibbonLayout.Frame
open TileCharge Ribbon Bosboom Path
variable {p q : Path} {A B C : Cell} {R S : Cell → Prop} {x y t : Int}

structure Stroke (p : Path) (A B : Cell) (R : Cell → Prop) : Prop where
  simple : p.Simple
  wide : 2≤p.len
  start : p.start=A
  stop : p.finish=B
  sits : ∀ u, p.Has u → R u

theorem Stroke.flip (h : Stroke p A B R) : Stroke p.rev B A R :=
  ⟨h.simple.rev,h.wide,(rev_start _).trans h.stop,(rev_finish _).trans h.start,
    fun u m => h.sits u ((rev_has _ _).mp m)⟩

theorem Stroke.merge (h : Stroke p A B R) (g : Stroke q B C S)
    (apart : ∀ u, R u → S u → u=B) :
    Stroke (p.join q) A C (fun u => R u ∨ S u) := by
  have step := h.stop.trans g.start.symm
  refine ⟨h.simple.join g.simple step ?_,by rw [join_len]; have := h.wide; omega,
    (join_start _ _).trans h.start,(join_finish step).trans g.stop,?_⟩
  · intro u a b
    exact (apart _ (h.sits _ a) (g.sits _ b)).trans h.stop.symm
  intro u a
  exact ((join_has step).mp a).imp (h.sits u) (g.sits u)

theorem Stroke.interior (h : Stroke p A B R) {u : Cell} (m : p.Interior u) :
    R u ∧ u≠A ∧ u≠B := by
  obtain ⟨i,l,r,rfl⟩ := m
  refine ⟨h.sits _ ⟨i,by omega,rfl⟩,?_,?_⟩
  · intro e
    have := h.simple.inj i 0 (by omega) (by omega) (e.trans h.start.symm)
    omega
  intro e
  have := h.simple.inj i p.len (by omega) (by omega) (e.trans h.stop.symm)
  omega

theorem horiz (y : Int) (h : x+2≤t) :
    Stroke (right y x t) (x,y) (t,y) (fun p => p.2=y ∧ x≤p.1 ∧ p.1≤t) :=
  ⟨right_simple (by omega),by have := Int.toNat_of_nonneg (show 0≤t-x by omega); simp only [right]; omega,right_start _ _ _,
    right_finish (by omega),fun _ u => (right_has (by omega)).mp u⟩

theorem vert (x : Int) (h : y+2≤t) :
    Stroke (down x y t) (x,y) (x,t) (fun p => p.1=x ∧ y≤p.2 ∧ p.2≤t) :=
  ⟨down_simple (by omega),by have := Int.toNat_of_nonneg (show 0≤t-y by omega); simp only [down]; omega,down_start _ _ _,
    down_finish (by omega),fun _ u => (down_has (by omega)).mp u⟩

def stem := ((right 0 0 60).join (down 60 0 yTop)).join (right yTop 60 170)

theorem stem_path : Stroke stem origin (170,yTop)
    (fun p => ((p.2=0 ∧ 0≤p.1 ∧ p.1≤60) ∨ (p.1=60 ∧ 0≤p.2 ∧ p.2≤yTop)) ∨
      (p.2=yTop ∧ 60≤p.1 ∧ p.1≤170)) := by
  refine Stroke.merge ?_ (horiz yTop (show 60+2≤(170:Int) by decide)) ?_
  · exact (horiz 0 (show 0+2≤(60:Int) by decide)).merge (vert 60 (show 0+2≤yTop by decide)) (by
      intro p l r; exact Prod.ext r.1 l.1)
  intro p l r
  exact Prod.ext (by omega) r.1

def roof (x z : Int) :=
  (((down x 70 yTop).rev).join (right 70 x z)).join (down z 70 yTop)

theorem roof_path {x z : Int} (b : x+2≤z) : Stroke (roof x z) (x,yTop) (z,yTop)
    (fun p => ((p.1=x ∧ 70≤p.2 ∧ p.2≤yTop) ∨ (p.2=70 ∧ x≤p.1 ∧ p.1≤z)) ∨
      (p.1=z ∧ 70≤p.2 ∧ p.2≤yTop)) := by
  refine Stroke.merge ?_ (vert z (show 70+2≤yTop by decide)) ?_
  · exact (vert x (show 70+2≤yTop by decide)).flip.merge (horiz 70 b) (by
      intro p l r; exact Prod.ext l.1 r.1)
  intro p l r
  exact Prod.ext r.1 (by omega)

def knee (x : Int) (n : Nat) :=
  ((right yTop x (x+100)).join (down (x+100) yTop (yBottom n))).join
    (right (yBottom n) x (x+100)).rev

theorem knee_path (x : Int) (n : Nat) : Stroke (knee x n) (x,yTop) (x,yBottom n)
    (fun p => ((p.2=yTop ∧ x≤p.1 ∧ p.1≤x+100) ∨
      (p.1=x+100 ∧ yTop≤p.2 ∧ p.2≤yBottom n)) ∨
      (p.2=yBottom n ∧ x≤p.1 ∧ p.1≤x+100)) := by
  have h : yTop+2≤yBottom n := by unfold yTop yBottom H; omega
  refine Stroke.merge ?_ (horiz (yBottom n) (show x+2≤x+100 by omega)).flip ?_
  · exact (horiz yTop (show x+2≤x+100 by omega)).merge (vert (x+100) h) (by
      intro p l r; exact Prod.ext r.1 l.1)
  intro p l r
  exact Prod.ext (by omega) r.1

def lap (x z y : Int) :=
  (((down x y (y+30)).join (right (y+30) x z)).join (down z y (y+30)).rev).rev

theorem lap_path {x z : Int} (y : Int) (b : x+2≤z) : Stroke (lap x z y) (z,y) (x,y)
    (fun p => ((p.1=x ∧ y≤p.2 ∧ p.2≤y+30) ∨ (p.2=y+30 ∧ x≤p.1 ∧ p.1≤z)) ∨
      (p.1=z ∧ y≤p.2 ∧ p.2≤y+30)) := by
  apply Stroke.flip
  refine Stroke.merge ?_ (vert z (show y+2≤y+30 by omega)).flip ?_
  · exact (vert x (show y+2≤y+30 by omega)).merge (horiz (y+30) b) (by
      intro p l r; exact Prod.ext l.1 r.1)
  intro p l r
  exact Prod.ext r.1 (by omega)

end RibbonLayout.Frame
