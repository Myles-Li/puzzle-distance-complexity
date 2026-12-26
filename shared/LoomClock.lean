-- SPDX-License-Identifier: MIT
import BeltChoice
/-!
每一拍为连续两圈。全部坐标在随动系中，A 行须加回已左移的 2t 格，其他行不变。
每一拍先把 C 行存储对与 A 行经过的对互换。落在指定窗口外的运动不参与编码。
-/
namespace Loom
abbrev XY := Int × Int
abbrev Step := Nat → Int → XY → XY
variable {r : Nat}

def center (L : Int) (r : Nat) := L+200*(r:Int)

def cut (L : Int) (p : Pick r) (t : Nat) : Int :=
  let z := center L r
  if t < r then z - 2*(p.f t : Int)
  else if 7*r≤t ∧ t<15*r ∧ (t-7*r)%2=0 then z-20*r-2*(((t-7*r)/2:Nat):Int)
  else if 17*r≤t ∧ t<25*r ∧ (t-17*r)%2=0 then z-2*(((t-17*r)/2:Nat):Int)
  else if 30*r≤t ∧ t<31*r then z-20*r-2*((3*r+(t-30*r)-p.f (t-30*r):Nat):Int)
  else L+300*(r:Int)

def Inside (a L : Int) (r : Nat) (v : XY) : Prop :=
  (v.1=a ∨ v.1=a-1) ∧ L+160*(r:Int)≤v.2 ∧ v.2≤L+250*(r:Int)

def Gate (a c : Int) (t : Nat) (v : XY) : XY :=
  let d := c+1+2*(t:Int)
  if v=(a-1,c) then (a,d)
  else if v=(a-1,c+1) then (a,d+1)
  else if v=(a,d) then (a-1,c)
  else if v=(a,d+1) then (a-1,c+1)
  else v

-- 固定时刻所有合法选法在窗口外的作用相同。窗口内的作用就是上式。
structure Law (a L : Int) (r : Nat) (F : Step) : Prop where
  on : ∀ (p : Pick r) t, t < 31*r → ∀ v, Inside a L r v →
    F t (cut L p t) v=Gate a (cut L p t) t v
  off : ∀ (p q : Pick r) t, t < 31*r → ∀ v, ¬ Inside a L r v →
    ¬ Inside a L r (F t (cut L p t) v) ∧ F t (cut L p t) v=F t (cut L q t) v

def play (L : Int) (F : Step) (p : Pick r) : Nat → XY → XY
  | 0,v => v
  | t+1,v => F t (cut L p t) (play L F p t v)

-- 下面是组合层的目标。第 r 拍的观察点取入带前同一张 A 行牌。
def Final (_a L : Int) (r : Nat) (F : Step) := ∀ p q : Pick r,
  ∀ v, play L F p (31*r) v=play L F q (31*r) v
def Split (a L : Int) (r : Nat) (F : Step) := ∀ p q : Pick r,
  (∀ v, Inside a L r v → play L F p r v=play L F q r v) →
  ∀ i, i<r → p.f i=q.f i

end Loom

