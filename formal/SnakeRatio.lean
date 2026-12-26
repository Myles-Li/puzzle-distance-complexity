-- SPDX-License-Identifier: MIT
-- 相对于输出盘自身的曼哈顿总距定阈值。必须先消去绕行块个数对总距的反馈。
import SnakeLength
import SnakeCompile
namespace MDFlow.Input.Fraction
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair MDStair.Snake
set_option maxHeartbeats 2300000
set_option maxRecDepth 4400
variable {cs : Raw} {a b N S : Nat}

def level (a b S : Nat) := a*S/(2*b-4*a)

theorem match_score (S : Nat) (p : 0<b) (h : 16*a≤b) :
    a*(S+4*level a b S)/b/2=level a b S := by
  let t := level a b S
  let r := a*S%(2*b-4*a)
  have e : (2*b-4*a)*t+r=a*S := Nat.div_add_mod _ _
  have low : r<2*b-4*a := Nat.mod_lt _ (by omega)
  have z : (2*b-4*a)*t+a*(4*t)=2*b*t := by
    rw [← Nat.mul_assoc a, Nat.mul_comm a 4,← Nat.add_mul,
      Nat.sub_add_cancel (show 4*a≤2*b by omega)]
  have q : a*(S+4*t)=2*b*t+r := by rw [Nat.mul_add]; omega
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm b 2,q,
    Nat.mul_add_div (show 2*b>0 by omega),Nat.div_eq_of_lt (show r<2*b by omega)]
  rfl

theorem small (S : Nat) (h : 16*a≤b) : 28*level a b S≤S := by
  by_cases e : a=0
  · simp [level,e]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero e)
  rw [←Nat.mul_assoc,Nat.mul_comm a 28]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 28*a≤2*b-4*a by omega))
    (Nat.mul_comm (2*b-4*a) _ ▸ Nat.div_mul_le_self (a*S) (2*b-4*a))

def base (cs : Raw) := price (Area.newSide cs)+Sharp.budget cs

theorem density (cs : Raw) (h : Three cs) :
    256*base cs≤28*(Area.newSide cs*Area.newSide cs) := by
  have h1 := price_bound (N:=Area.newSide cs) (by have q := Area.side_bounds cs h; omega)
  have h2 : 28*Sharp.budget cs≤Sharp.side cs*Sharp.side cs := (MDGrid.input_ratio cs).1
  have e : Area.newSide cs*Area.newSide cs=16*(Sharp.side cs*Sharp.side cs) := by
    rw [Area.newSide,Nat.mul_mul_mul_comm]
  unfold base
  omega

def quota (cs : Raw) (a b : Nat) := 2*level a b (base cs)

theorem room (h : Three cs) (u : 16*a≤b) :
    Area.fits (Area.newSide cs) (quota cs a b) := by
  have v := small (base cs) u
  have m := density cs h
  unfold Area.fits quota
  omega

theorem feedback (cs : Raw) (c : Nat) (k : Area.fits (Area.newSide cs) c) :
    Geo.score (Area.newSide cs) (Area.board cs (Area.newSide cs) c (Nat.le_refl _) k)=
      base cs+4*(c/2) := by
  let N := Area.newSide cs
  let R := Area.platform cs N c (Nat.le_refl _) k
  have g : Fit (Sharp.side cs) N :=
    ⟨(Sharp.real cs).pos, Area.large cs, Nat.le_refl _⟩
  have sum := (finish R (Sharp.filled cs) (Sharp.corner_blank cs) (Sharp.short cs)
    (Area.initial cs) (Area.size cs)).score
  have e : R.cells.length+1=price N := cost g
  rw [e, ←Nat.add_assoc] at sum
  exact sum

theorem adapt {B : Normal N} {w : List Pos} {c j : Nat}
    (r : Area.Answer cs N c B w) (eq : j/2=c/2) :
    Area.Answer cs N j B w := by
  refine ⟨r.full,r.corner_blank,r.short,r.supplied,?_,?_,?_,?_⟩
  · rw [eq]; exact r.length
  · rw [eq]; exact r.yes
  · rw [eq]; exact r.no
  constructor
  · rintro ⟨k,h,l⟩
    exact Classical.byContradiction fun u => by
      have low := (r.no u).2 _ l
      omega
  intro p
  refine ⟨_,?_,(r.yes p).1⟩
  omega

theorem compare (h : Three cs) (p : 0<b) (u : 16*a≤b) :
    let N := Area.newSide cs
    let c := quota cs a b
    let B := Area.board cs N c (Nat.le_refl _) (room h u)
    let w := Area.supplied cs N c (Nat.le_refl _) (room h u)
    Area.Answer cs N (a*Geo.score N B/b) B w := by
  dsimp only
  apply adapt (Area.compile h (Nat.le_refl _) (room h u))
  rw [feedback]
  have z : quota cs a b/2=level a b (base cs) := by unfold quota; omega
  rw [z]; exact match_score _ p u

#print axioms match_score
#print axioms density
#print axioms feedback
#print axioms compare
end MDFlow.Input.Fraction

