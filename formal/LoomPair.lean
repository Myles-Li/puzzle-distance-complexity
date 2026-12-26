-- SPDX-License-Identifier: MIT
import LoomBand

/-!
同一槽上连续绕行两圈。把中行已经全体向左平移的量加回坐标，
这两圈在编码区的净效果就是两对数字块各自的交换。
-/
open Belt ClearRows Parking OptimalSearch
namespace Loom
def shift (a k : Int) (v : XY) : XY :=
  if v.1=a then (a,v.2+k) else v

def pair (a u w c : Int) (v : XY) :=
  lap a (u+1) (w-1) c (lap a u w c v)

def step (a L R : Int) : Step := fun t c v =>
  shift a (2*((t:Int)+1)) (pair a (L+2*t) (R-2*t) c (shift a (-(2*(t:Int))) v))

variable {a u w c x y L R : Int} {r t : Nat}

theorem shift_cancel (a k : Int) (v : XY) : shift a (-k) (shift a k v)=v := by
  rcases v with ⟨x,y⟩
  by_cases e : x=a <;> simp [shift,e] <;> omega

theorem shift_inv (a k : Int) (v : XY) : shift a k (shift a (-k) v)=v := by
  have h := shift_cancel a (-k) v
  rw [Int.neg_neg] at h
  exact h

structure Room (u w c : Int) : Prop where
  left : u+5≤c
  right : c+5≤w

theorem Room.one (h : Room u w c) : Slot u w c := by
  cases h; constructor <;> omega

theorem Room.two (h : Room u w c) : Slot (u+1) (w-1) c := by
  cases h; constructor <;> omega

theorem pair_c (h : Room u w c) (a y : Int) :
    pair a u w c (a-1,y) =
      if y=c then (a,c-1) else if y=c+1 then (a,c) else (a-1,y) := by
  have l := h.left
  have r := h.right
  unfold pair
  rw [lapC h.one]
  by_cases e : y=c
  · subst y; rw [if_pos rfl,lapA h.two]
    simp only [if_pos rfl]
    split <;> try omega
    split <;> try omega
    rw [if_pos (by omega)]
    simp
  by_cases f : y=c+1
  · subst y; rw [if_neg e,if_pos rfl,lapC h.two]
    simp [e]
  rw [if_neg e,if_neg f,lapC h.two]
  simp [e,f]

theorem pair_a (h : Room u w c) (a y : Int) :
    pair a u w c (a,y) =
      if y=c+1 then (a-1,c)
      else if y=c+2 then (a-1,c+1)
      else if y=u+2 then (a+1,u+1)
      else if y=u+4 then (a+1,u+2)
      else if u+1<y ∧ y≤w then (a,y-2)
      else if y=u+1 then (a,u)
      else (a,y) := by
  have l := h.left
  have r := h.right
  unfold pair
  rw [lapA h.one]
  by_cases e : y=c+1
  · rw [if_pos e,if_pos e,lapC h.two]
    simp; omega
  by_cases f : y=u+2
  · rw [if_neg e,if_pos f,lapB h.two]
    simp only [if_neg e,if_neg (show y≠c+2 by omega),if_pos f]
    rw [if_neg (by omega),if_neg (by omega)]
  rw [if_neg e,if_neg f,lapA h.two]
  simp only [if_neg e,if_neg f]
  repeat first | rfl | omega | (apply Prod.ext <;> simp only <;> omega) | split

theorem pair_b (h : Room u w c) (a y : Int) :
    pair a u w c (a+1,y) =
    if y=w then (a,w)
    else if y=w-2 then (a,w-1)
    else if u+1≤y ∧ y<w-2 then (a+1,y+2)
    else if y=w-1 then (a+1,w)
    else (a+1,y) := by
  have l := h.left
  have r := h.right
  unfold pair
  rw [lapB h.one]
  by_cases e : y=w
  · rw [if_pos e,if_pos e,lapA h.two]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [if_neg e,if_neg e,lapB h.two]
  repeat first | rfl | omega | (apply Prod.ext <;> simp only <;> omega) | split

theorem pair_other (n : x≠a) (g : x≠a-1) (b : x≠a+1) :
    pair a u w c (x,y)=(x,y) := by
  unfold pair
  rw [lapOther n g b,lapOther n g b]

