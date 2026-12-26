-- SPDX-License-Identifier: MIT
import GeoPlain
/-!
在正在缩小的长方形内部，一块尚可能参与下一步的牌没有换行。
回程行只向右，其余行只向左。离开长方形的牌无需继续记录方向。
-/
namespace Geo
set_option maxHeartbeats 1800000
variable {X Y Q u w t U W V Z s l : Int} {x v : XY} {f g : Flow}

def Live (Q u w t : Int) (x v : XY) :=
  u < v.2 → v.2 ≤ w →
  x.1=v.1 ∧ (v.1=Q → x.2≤v.2) ∧ (v.1≠Q → v.2≤x.2 ∧ x.2≤v.2+t)

def Advance (Q u w t U W s : Int) (f : Flow) :=
  ∀ x v, Live Q u w t x v →
    md x (f v).pos = md x v+(f v).cost ∧ Live Q U W s x (f v).pos

def Support (a b c d k l : Int) (f : Flow) :=
  ∀ v, f v=⟨v,0⟩ ∨
    (a≤v.1 ∧ v.1≤b ∧ c<v.2 ∧ d≤(f v).pos.1 ∧ (f v).pos.1≤k ∧ l≤(f v).pos.2)

theorem Advance.join (h : Advance Q u w t U W s f) (e : Advance Q U W s V Z l g) :
    Advance Q u w t V Z l (compose f g) := by
  intro x v ok
  obtain ⟨a,b⟩ := h x v ok
  obtain ⟨c,d⟩ := e x _ b
  exact ⟨by simp only [compose,c,a,Nat.add_assoc],d⟩

section
variable {a b c d k i j h m e r : Int}
theorem Support.join (hf : Support a b c d k l f) (hg : Support a b c d k l g) :
    Support a b c d k l (compose f g) := by
  intro v
  rcases hf v with off|move
  · simpa only [compose,off,Nat.zero_add] using hg v
  right
  rcases hg (f v).pos with off|step
  · simpa only [compose,off] using move
  exact ⟨move.1,move.2.1,move.2.2.1,step.2.2.2⟩

theorem Support.relax (hf : Support a b c d k l f) (ha : i≤a) (hb : b≤j)
    (hc : h≤c) (hd : m≤d) (hk : k≤e) (hl : r≤l) :
    Support i j h m e r f := by
  intro v
  rcases hf v with off|move
  · exact .inl off
  right
  omega
end

theorem plainLap_support (r : X<Q) (b : u+2≤w) :
    Support X Q u X Q u (plainLap X Q u w) := by
  intro v
  simp only [plainLap,tailLap,compose,line_right (by omega : u≤w),line_down (Int.le_of_lt r),
    line_left (by omega : u+1≤w),line_up (Int.le_of_lt r)]
  repeat' first | exact .inl trivial | exact .inl rfl | (right; omega) | (split <;> try simp only)

theorem plainLap_advance (r : X<Q) (b : u+2≤w) :
    Advance Q u w t (u+1) (w-1) (t+1) (plainLap X Q u w) := by
  intro x v ok
  by_cases e : u<v.2 ∧ v.2≤w
  · have h := ok e.1 e.2
    simp only [plainLap,tailLap,compose,md,Live,line_right (by omega : u≤w),
      line_down (Int.le_of_lt r),line_left (by omega : u+1≤w),line_up (Int.le_of_lt r)]
    repeat' first | omega | (split <;> try simp only) | constructor | intro
  · have off : plainLap X Q u w v=⟨v,0⟩ := by
      simp only [plainLap,tailLap,compose,line_right (by omega : u≤w),
        line_down (Int.le_of_lt r),line_left (by omega : u+1≤w),line_up (Int.le_of_lt r)]
      repeat' first | rfl | omega | (split <;> try simp only)
    rw [off]
    exact ⟨rfl,by simp only [Live]; omega⟩

end Geo
