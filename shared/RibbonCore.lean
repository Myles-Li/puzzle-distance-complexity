-- SPDX-License-Identifier: MIT
-- 一层相邻交换的 60×60 中心框，坐标相对中心。四列从左到右为 r3、r2、r1、r0。
-- 每条竖列有左右两翼，翼各含四点。中心框没有普通格边交叉。
import RibbonCoords
import RibbonPath
namespace RibbonLayout.Core
open TileCharge

abbrev Lane := Fin 4

inductive Vertex where
  | pivot (k : Lane) (bottom : Bool)
  | wing (k : Lane) (right : Bool) (t : Lane)
  deriving DecidableEq

inductive Arc where
  | stem (k : Lane) (bottom : Bool)
  | turn (k : Lane) (right bottom : Bool)
  | side (k : Lane) (right : Bool) (t : Fin 3)
  | cross (k : Fin 3) (t : Lane)
  | exit (right : Bool) (t : Lane)
  deriving DecidableEq

def low (k : Fin 3) : Lane := ⟨k.val,by omega⟩
def high (k : Fin 3) : Lane := ⟨k.val+1,by omega⟩
def rim (b : Bool) : Lane := if b then 3 else 0
def shift (b : Bool) (r : Int) : Int := if b then r else -r
def stripe (k : Lane) (b : Bool) := offset k + shift b 3

def point (c : Cell) : Vertex → Cell
  | .pivot k h => (c.1+offset k,c.2+shift h 24)
  | .wing k b t => (c.1+stripe k b,c.2+offset t)

def xPort (c : Cell) (b : Bool) (t : Lane) : Cell := (c.1+shift b 30,c.2+offset t)
def yPort (c : Cell) (k : Lane) (h : Bool) : Cell := (c.1+offset k,c.2+shift h 30)

def first (c : Cell) : Arc → Cell
  | .stem k h => point c (.pivot k h)
  | .turn k _ h => point c (.pivot k h)
  | .side k b t => point c (.wing k b (low t))
  | .cross k t => point c (.wing (low k) true t)
  | .exit b t => point c (.wing (rim b) b t)

def last (c : Cell) : Arc → Cell
  | .stem k h => yPort c k h
  | .turn k b h => point c (.wing k b (rim h))
  | .side k b t => point c (.wing k b (high t))
  | .cross k t => point c (.wing (high k) false t)
  | .exit b t => xPort c b t

-- 正负方向的整数直段，统一用首端坐标表述。
def horiz (x y z : Int) : Path :=
  if x < z then Path.right y x z else (Path.right y z x).rev
def vert (x y z : Int) : Path :=
  if y < z then Path.down x y z else (Path.down x z y).rev

def route (c : Cell) (e : Arc) : Path :=
  let u := first c e
  let v := last c e
  match e with
  | .stem .. | .side .. => vert u.1 u.2 v.2
  | .cross .. | .exit .. => horiz u.1 u.2 v.1
  | .turn .. => (horiz u.1 u.2 v.1).join (vert v.1 u.2 v.2)

def between (a b x : Int) := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

def region (u v p : Cell) : Prop :=
  between u.1 v.1 p.1 ∧ between u.2 v.2 p.2 ∧ (p.2 = u.2 ∨ p.1 = v.1)

structure Nice (u v : Cell) (p : Path) : Prop where
  start : p.start = u
  finish : p.finish = v
  simple : p.Simple
  length : 2 ≤ p.len
  covers : ∀ a, p.Has a → region u v a

variable {x y z w : Int}
theorem horiz_nice (h : x + 2 ≤ z ∨ z + 2 ≤ x) :
    Nice (x,y) (z,y) (horiz x y z) := by
  unfold horiz
  split
  · rename_i lt
    refine ⟨Path.right_start _ _ _,Path.right_finish (by omega),Path.right_simple lt,?_,?_⟩
    · have ht := Int.toNat_of_nonneg (show 0 ≤ z-x by omega)
      simp only [Path.right]; omega
    intro a ha
    obtain ⟨ay,ax,bx⟩ := (Path.right_has (by omega)).mp ha
    exact ⟨Or.inl ⟨ax,bx⟩,Or.inl ⟨by change y ≤ a.2; omega,by change a.2 ≤ y; omega⟩,Or.inl ay⟩
  · rename_i n
    refine ⟨by rw [Path.rev_start,Path.right_finish (by omega)],
      by rw [Path.rev_finish,Path.right_start],(Path.right_simple (by omega)).rev,?_,?_⟩
    · have ht := Int.toNat_of_nonneg (show 0 ≤ x-z by omega)
      simp only [Path.rev,Path.right]; omega
    intro a ha
    rw [Path.rev_has,Path.right_has (by omega)] at ha
    simp [region,between,ha.1]
    omega

theorem vert_nice (h : y + 2 ≤ z ∨ z + 2 ≤ y) :
    Nice (x,y) (x,z) (vert x y z) := by
  unfold vert
  split
  · rename_i lt
    refine ⟨Path.down_start _ _ _,Path.down_finish (by omega),Path.down_simple lt,?_,?_⟩
    · have ht := Int.toNat_of_nonneg (show 0 ≤ z-y by omega)
      simp only [Path.down]; omega
    intro a ha
    rw [Path.down_has (by omega)] at ha
    simp [region,between,ha.1]
    omega
  · rename_i n
    refine ⟨by rw [Path.rev_start,Path.down_finish (by omega)],
      by rw [Path.rev_finish,Path.down_start],(Path.down_simple (by omega)).rev,?_,?_⟩
    · have ht := Int.toNat_of_nonneg (show 0 ≤ y-z by omega)
      simp only [Path.rev,Path.down]; omega
    intro a ha
    rw [Path.rev_has,Path.down_has (by omega)] at ha
    simp [region,between,ha.1]
    omega

theorem corner_nice (h : x + 2 ≤ z ∨ z + 2 ≤ x) (v : y + 2 ≤ w ∨ w + 2 ≤ y) :
    Nice (x,y) (z,w) ((horiz x y z).join (vert z y w)) := by
  have a := horiz_nice (y := y) h
  have b := vert_nice (x := z) v
  have eq := a.finish.trans b.start.symm
  refine ⟨(Path.join_start _ _).trans a.start,(Path.join_finish eq).trans b.finish,?_,
    by rw [Path.join_len]; exact Nat.le_trans a.length (Nat.le_add_right _ _),?_⟩
  · apply Path.Simple.join a.simple b.simple eq
    intro t ht hu
    have s := a.covers t ht
    have r := b.covers t hu
    simp only [region,between] at s r
    rw [a.finish]
    exact Prod.ext (by simp; omega) (by simp; omega)
  · intro t ht
    rw [Path.join_has eq] at ht
    rcases ht with ht | ht
    · have m := a.covers t ht
      simp only [region,between] at m ⊢
      omega
    · have m := b.covers t ht
      simp only [region,between] at m ⊢
      omega

theorem nice (c : Cell) (e : Arc) : Nice (first c e) (last c e) (route c e) := by
  cases e with
  | stem k h =>
    apply vert_nice
    cases h <;> simp [first,last,point,yPort,shift] <;> omega
  | turn k b h =>
    apply corner_nice
    · cases b <;> simp [first,last,point,stripe,shift] <;> omega
    · cases h <;> simp [first,last,point,offset,rim,shift] <;> omega
  | side k b t =>
    apply vert_nice
    simp [first,last,point,offset,low,high]
    omega
  | cross k t =>
    apply horiz_nice
    simp [first,last,point,stripe,offset,low,high,shift]
    omega
  | exit b t =>
    apply horiz_nice
    cases b <;> simp [first,last,xPort,point,rim,stripe,offset,shift] <;> omega

end RibbonLayout.Core

