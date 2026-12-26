-- SPDX-License-Identifier: MIT
import GeoFront
/-! 分段之间先向右推进一列，再换行。这样在竖直方向上不会原路退回。 -/
namespace Geo
set_option maxHeartbeats 850000
variable {X Y Q u w t a b : Int} {n : Nat}

theorem plainPair_advance (r : X<Q) (b : u+4≤w) :
    Advance Q u w t (u+2) (w-2) (t+2) (plainPair X Q u w) := by
  rw [show w-2=w-1-1 by omega]
  have h := (plainLap_advance (t:=t) (u:=u) (w:=w) r (by omega)).join
    (plainLap_advance (u:=u+1) (w:=w-1) r (by omega))
  rw [show u+2=u+1+1 by omega,show t+2=t+1+1 by omega]
  exact h

theorem plainPair_support (r : X<Q) (b : u+4≤w) :
    Support X Q u X Q u (plainPair X Q u w) := by
  apply Support.join (plainLap_support r (by omega))
  exact (plainLap_support (u:=u+1) (w:=w-1) r (by omega)).relax
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def drop (X Y u : Int) : Flow := line (X,u+1) (Y,u+1)
def jump (X Y u : Int) : Flow :=
  compose (line (X,u) (X,u+1)) (drop X Y u)

theorem sound_drop (ha : 1≤Y) (hb : Y≤n) (hc : 0≤u) (hd : u+1≤n) :
    Sound n (X,u+1) (Y,u+1) (drop X Y u) := by
  apply sound_line <;> simp [ClearRows.InBoard] <;> omega

theorem sound_jump (h : 1≤X) (p : X≤n) (ha : 1≤Y) (hb : Y≤n) (hc : 0≤u)
    (hd : u+1≤n) : Sound n (X,u) (Y,u+1) (jump X Y u) := by
  exact Sound.join (b:=(X,u+1))
    (by apply sound_line <;> simp [ClearRows.InBoard] <;> omega)
    (sound_drop ha hb hc hd)

theorem drop_off {v : XY} (n : v.2≠u+1) : drop X Y u v=⟨v,0⟩ := by
  rcases Int.le_total X Y with h|h
  · simp [drop,line_down h,n]
  · simp [drop,line_up h,n]

theorem jump_off {v : XY} (n : v.2≠u+1) : jump X Y u v=⟨v,0⟩ := by
  simp only [jump,compose,line_right (by omega : u≤u+1),if_neg
      (by omega : ¬(v.1=X ∧ u<v.2 ∧ v.2≤u+1)),drop_off n]

theorem drop_advance (b : u+1≤w) :
    Advance Q u w t (u+1) w t (drop X Y u) := by
  intro x v ok
  by_cases col : v.2=u+1
  · have h := (ok (by omega) (by omega)).1
    rcases Int.le_total X Y with r|r
    · simp only [drop,line_down r,md,Live]
      split <;> simp only <;> omega
    · simp only [drop,line_up r,md,Live]
      split <;> simp only <;> omega
  rw [drop_off col]
  exact ⟨rfl,fun l r => ok (Int.lt_trans (by omega : u<u+1) l) r⟩

theorem jump_act (X Y u : Int) (v : XY) :
    jump X Y u v=if v.1=X ∧ v.2=u+1 then ⟨(X,u),1⟩ else drop X Y u v := by
  simp only [jump,compose,line_right (by omega : u≤u+1)]
  split
  · rename_i h
    have e := h.1
    have d : v.2-1=u := by omega
    rw [if_pos (by omega)]
    simp only [d,e,drop_off (by simp only; omega : (X,u).2≠u+1)]
  rw [if_neg (by omega)]
  simp

theorem jump_advance (b : u+1≤w) (r : X<Q) :
    Advance Q u w t (u+1) w t (jump X Y u) := by
  intro x v ok
  rw [jump_act]
  split
  · have h := ok (by omega) (by omega)
    simp only [md,Live]
    omega
  exact drop_advance b x v ok

theorem drop_support (lx : a≤X) (ly : a≤Y) (rx : X≤b) (ry : Y≤b+1) :
    Support a (b+1) u a b (u+1) (drop X Y u) := by
  intro v
  rcases Int.le_total X Y with r|r
  · simp only [drop,line_down r]; split
    · right; simp only; omega
    · exact .inl rfl
  simp only [drop,line_up r]; split
  · right; simp only; omega
  · exact .inl rfl

theorem jump_support (lx : a≤X) (ly : a≤Y) (rx : X≤b) (ry : Y≤b+1) :
    Support a (b+1) u a b u (jump X Y u) := by
  intro v; rw [jump_act]
  split
  · right; simp only; omega
  exact (drop_support (u:=u) lx ly rx ry).relax (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) v

end Geo
