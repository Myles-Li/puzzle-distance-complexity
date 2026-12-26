-- SPDX-License-Identifier: MIT
import TileBar
/-!
一条折线以内点可通的直段首尾相接。两条不同的折线只允许在特定端点接触。
-/
namespace Tiles
open TileCharge Coarse
variable {x y z p q r t : Cell} {U : Cell → Prop} {F W W' : EdgeSet}

theorem Uniform.union (h : Coherent (fun x y => W x y ∨ W' x y) U F)
    (a : Uniform W F) (b : Uniform W' F) (u : U p)
    (e : W p x) (f : W' p y) :
    Uniform (fun s t => W s t ∨ W' s t) F := by
  intro c d k l m n g
  rcases m with m|m <;> rcases n with n|n
  · exact a _ _ _ _ m n g
  · exact b _ _ _ _ f n (h.2 _ _ _ u (Or.inl e) (Or.inr f) (a _ _ _ _ m e g))
  · exact a _ _ _ _ e n (h.2 _ _ _ u (Or.inr f) (Or.inl e) (b _ _ _ _ m f g))
  · exact b _ _ _ _ m n g

-- 直接比较闭包围盒。若相交，必须是两个方向均退化到所列的一个点。
def narrow (caps : List Cell) (p q x y : Cell) :=
  let lx := max (min p.1 q.1) (min x.1 y.1)
  let hx := min (max p.1 q.1) (max x.1 y.1)
  let ly := max (min p.2 q.2) (min x.2 y.2)
  let hy := min (max p.2 q.2) (max x.2 y.2)
  decide (hx < lx ∨ hy < ly ∨ (hx=lx ∧ hy=ly ∧ (lx,ly)∈caps))

theorem narrow_ok {caps : List Cell} (h : narrow caps p q x y = true)
    (m : Covered p q t) (n : Covered x y t) :
    t∈caps ∧ ∀ z, Covered p q z → Covered x y z → t = z := by
  unfold narrow at h
  dsimp only at h
  have o := of_decide_eq_true h
  unfold Covered at *
  rcases o with h|h|⟨a,b,c⟩
  · omega
  · omega
  · constructor
    · exact (show (max (min p.1 q.1) (min x.1 y.1),max (min p.2 q.2) (min x.2 y.2))=t from Prod.ext (by simp only; omega) (by simp only; omega)) ▸ c
    · intros; apply Prod.ext <;> omega

-- 折线以至少一个起始点 p 和至少一个后继点构成。
def ink (p : Cell) : List Cell → EdgeSet
  | [] => fun _ _ => False
  | q::xs => fun x y => Segment p q x y ∨ ink q xs x y

def inkTest (p : Cell) : List Cell → Cell → Cell → Bool
  | [],_,_ => false
  | q::xs,x,y => decide (Segment p q x y) || inkTest q xs x y

def clearBar (caps : List Cell) (p q : Cell) :=
  decide (Bar p q ∧ Local p ∧ Local q) &&
  caps.all (fun x => decide (Covered p q x → x=p ∨ x=q))

def tidy (caps : List Cell) (p : Cell) : List Cell → Bool
  | [] => false
  | [q] => clearBar caps p q
  | q::r::xs => clearBar caps p q && decide (q ∉ caps) && tidy caps q (r::xs)

variable {xs ys caps : List Cell}

theorem ink_ok : inkTest p xs x y = true ↔ ink p xs x y := by
  induction xs generalizing p with
  | nil => simp [inkTest,ink]
  | cons q xs ih => simp [inkTest,ink,ih]

theorem clearBar_ok (h : clearBar caps p q=true) :
    (Bar p q ∧ Local p ∧ Local q) ∧ Safe p q (fun t => t∉caps) := by
  simp only [clearBar,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1,fun x c a b m => Or.elim (h.2 x m c) a b⟩

theorem ink_flip (e : ink p xs x y) : ink p xs y x := by
  induction xs generalizing p with
  | nil => exact False.elim e
  | cons q xs ih =>
    simp only [ink] at *
    exact e.elim (fun d => Or.inl d.flip) (fun d => Or.inr (ih d))

theorem tidy_shape (h : tidy caps p xs=true) (e : ink p xs x y) : Local x ∧ Adj x y := by
  induction xs generalizing p with
  | nil => exact False.elim e
  | cons q xs ih =>
    have first : clearBar caps p q=true := by
      cases xs <;> simp [tidy] at h
      · exact h
      · exact h.1.1
    obtain ⟨_,a,b⟩ := (clearBar_ok first).1
    rw [ink] at e
    rcases e with bar|rest
    · exact ⟨bar.1.localize a b,bar.2.2⟩
    cases xs with
    | nil => exact False.elim rest
    | cons => simp only [tidy,Bool.and_eq_true] at h; exact ih h.2 rest

theorem tidy_join (h : tidy caps p xs=true) (safe : ∀ z, z∉caps → U z)
    (co : Coherent (ink p xs) U F) :
    (∃ q, ink p xs p q) ∧ Uniform (ink p xs) F := by
  induction xs generalizing p with
  | nil => simp [tidy] at h
  | cons q xs ih =>
    have first : clearBar caps p q=true := by
      cases xs <;> simp [tidy] at h
      · exact h
      · exact h.1.1
    obtain ⟨⟨bar,_,_⟩,can⟩ := clearBar_ok first
    obtain ⟨⟨u,eu⟩,⟨v,ev⟩⟩ := bar.ends
    have may : Safe p q U := fun t c a b => safe t (can t c a b)
    rw [ink] at co ⊢
    refine ⟨⟨u,Or.inl eu⟩,?_⟩
    have base := may.uniform bar (co.sub (fun _ _ g => Or.inl g))
    cases xs with
    | nil =>
      intro a b c d e f g
      exact base a b c d (Or.elim e id False.elim) (Or.elim f id False.elim) g
    | cons r ys =>
      simp only [tidy,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨t,et⟩,right⟩ := ih h.2 (co.sub (fun _ _ g => Or.inr g))
      exact Uniform.union co base right (safe q h.1.2) ev et

def aside (caps : List Cell) (p q r : Cell) : List Cell → Bool
  | [] => true
  | t::ts => narrow caps p q r t && aside caps p q t ts

def separate (caps : List Cell) (p : Cell) (r : Cell) (ys : List Cell) : List Cell → Bool
  | [] => true
  | q::xs => aside caps p q r ys && separate caps q r ys xs

def Split (caps : List Cell) (x y z : Cell) := x∈caps ∧ y≠z

theorem aside_ok (h : aside caps p q r ys=true)
    (a : Segment p q x y) (b : ink r ys x z) : Split caps x y z := by
  induction ys generalizing r with
  | nil => exact False.elim b
  | cons t ts ih =>
    simp only [aside,Bool.and_eq_true] at h
    rw [ink] at b
    rcases b with e|e
    · obtain ⟨shared,only⟩ := narrow_ok h.1 a.1 e.1
      refine ⟨shared,?_⟩
      intro eq
      subst z
      have same := only y a.2.1 e.2.1
      have adj := a.2.2
      rw [same] at adj
      unfold Adj at adj
      omega
    exact ih h.2 e

theorem separate_ok (h : separate caps p r ys xs=true)
    (a : ink p xs x y) (b : ink r ys x z) : Split caps x y z := by
  induction xs generalizing p with
  | nil => exact False.elim a
  | cons q xs ih =>
    simp only [separate,Bool.and_eq_true] at h
    rw [ink] at a
    exact a.elim (fun m => aside_ok h.1 m b) (fun m => ih h.2 m)

#print axioms separate_ok
#print axioms tidy_join
end Tiles

