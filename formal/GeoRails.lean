-- SPDX-License-Identifier: MIT
import GeoCorridor
/-! 两次经过外围分别用第一与第三列。这里检验外圈引道与数据区的交界。 -/
namespace Geo
set_option maxHeartbeats 1400000
variable {a h d : Int} {v : XY} {f g : Flow}

def leadUp (a : Int) := compose (line (a+6,1) (a+1,1)) (line (a+1,1) (a+1,4))
def exitUp (a h : Int) :=
  compose (line (a+1,h) (a,h)) (compose (line (a,h) (a,1)) (line (a,1) (a-2,1)))
def leadDown (a h : Int) :=
  compose (line (a-2,3) (a-1,3)) (line (a-1,3) (a-1,h+1))
def exitDown (a d : Int) :=
  compose (line (a+5,d) (a+5,3)) (line (a+5,3) (a+6,3))

def passUp (a h : Int) (f : Flow) := compose (leadUp a) (compose f (exitUp a h))
def passDown (a h d : Int) (g : Flow) := compose (leadDown a h) (compose g (exitDown a d))

def FrontZone (a : Int) (v : XY) := a+1≤v.1 ∧ v.1≤a+4 ∧ 4<v.2
def RearZone (a h d : Int) (v : XY) :=
  (a≤v.1 ∧ v.1≤a+4 ∧ h<v.2) ∨ (v.1=a+5 ∧ v.2=d)

def Interior (a h d : Int) (v : XY) := FrontZone a v ∨ RearZone a h d v

def FrontSafe (a h d : Int) (v : XY) :=
  (a+1≤v.1 ∧ v.1≤a+4 ∧ 4≤v.2) ∨ RearZone a h d v

def BackPath (a h d : Int) (v : XY) :=
  (v.1=a-1 ∧ 3≤v.2 ∧ v.2≤h+1) ∨
  (v.1=a+5 ∧ 3≤v.2 ∧ v.2<d) ∨ (v.1=a+6 ∧ v.2=3)

def HeadOff (a h : Int) (v : XY) :=
  ¬(v.1=a ∧ 1≤v.2 ∧ v.2≤h) ∧ ¬(v.2=1 ∧ a-2≤v.1 ∧ v.1<a)

def Rise (a h d : Int) (v : XY) (r : Token) :=
  a-2≤v.1 ∧ v.1<a+6 ∧ (v.1=a-2 → v.2=1) ∧
  a-2<r.pos.1 ∧ r.pos.1≤a+6 ∧ (r.pos.1=a+6 → r.pos.2=1) ∧
  ¬RearZone a h d r.pos ∧ ¬BackPath a h d r.pos ∧
  r.cost=md v r.pos

def Fall (a : Int) (v : XY) (r : Token) :=
  a-2<v.1 ∧ v.1≤a+6 ∧ (v.1=a+6 → v.2=3) ∧
  a-2≤r.pos.1 ∧ r.pos.1<a+6 ∧ (r.pos.1=a-2 → r.pos.2=3) ∧
  r.cost=md v r.pos

theorem lead_up (lo : 5≤h) (_hi : h<d) (a : Int) (v : XY) :
    leadUp a v=⟨v,0⟩ ∨
      (¬Interior a h d v ∧ ¬FrontZone a (leadUp a v).pos ∧
        HeadOff a h (leadUp a v).pos ∧ Rise a h d v (leadUp a v)) := by
  simp only [leadUp,compose,line_up (show a+1≤a+6 by omega),
    line_right (show (1:Int)≤4 by decide),Rise,md,BackPath,Interior,FrontZone,RearZone,HeadOff]
  repeat' first | exact .inl trivial | exact .inl rfl | (right; omega) |
    (split <;> try simp only)

theorem exit_up (lo : 5≤h) (_hi : h<d) (a : Int) (v : XY) :
    exitUp a h v=⟨v,0⟩ ∨ (¬HeadOff a h v ∧ Rise a h d v (exitUp a h v)) := by
  simp only [exitUp,compose,line_up (show a≤a+1 by omega),line_left (show 1≤h by omega),
    line_up (show a-2≤a by omega),HeadOff,Rise,BackPath,RearZone,md]
  repeat' first | exact .inl trivial | exact .inl rfl | (right; omega) |
    (split <;> try simp only)

theorem lead_down (lo : 5≤h) (hi : h<d) (a : Int) (v : XY) :
    leadDown a h v=⟨v,0⟩ ∨
      (BackPath a h d v ∧ (leadDown a h v).pos.1<a ∧ Fall a v (leadDown a h v)) := by
  simp only [leadDown,compose,line_down (show a-2≤a-1 by omega),
    line_right (show 3≤h+1 by omega),BackPath,Fall,md]
  repeat' first | exact .inl trivial | exact .inl rfl | (right; omega) |
    (split <;> try simp only)

theorem exit_down (lo : 5≤h) (hi : h<d) (a : Int) (v : XY) :
    exitDown a d v=⟨v,0⟩ ∨ (BackPath a h d v ∧ a+5≤v.1 ∧ Fall a v (exitDown a d v)) := by
  simp only [exitDown,compose,line_left (show 3≤d by omega),
    line_down (show a+5≤a+6 by omega),BackPath,Fall,md]
  repeat' first | exact .inl trivial | exact .inl rfl | (right; omega) |
    (split <;> try simp only)
end Geo
