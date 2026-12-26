/-
SPDX-License-Identifier: MIT
用 Pascal 递推表示二项式系数。lane a b = (a+b 取 a)。
目标定点的路径数为 lane a b，任意前缀的终盘数为 lane (a+1) (b+1)−1。
-/
import TinyRay
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {top : Bool} {u v : Normal n} {m : Nat}

def lane : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | a+1,b+1 => lane a (b+1)+lane (a+1) b
termination_by a b => a+b

theorem lane_pos (a b : Nat) : 0<lane a b := by
  induction a generalizing b with
  | zero => simp [lane]
  | succ a ih =>
    cases b with
    | zero => simp [lane]
    | succ b => rw [lane];have h := ih (b+1);omega

def width (top : Bool) (a b : Nat) := if top then lane a b else lane (a+1) (b+1)-1
def head (top : Bool) (a b : Nat) := if top=true → a+b=0 then 1 else 0
def above (top : Bool) (a b : Nat) := if a=0 then 0 else width top (a-1) b
def beside (top : Bool) (a b : Nat) := if b=0 then 0 else width top a (b-1)

theorem right_zero (a : Nat) : lane a 0=1 := by cases a <;> simp [lane]

theorem roll (top : Bool) (a b : Nat) :
    width top a b=head top a b+(above top a b+beside top a b) := by
  cases top
  · have u : above false a b=lane a (b+1)-1 := by cases a <;> simp [width,above,lane]
    have v : beside false a b=lane (a+1) b-1 := by cases b <;> simp [width,beside,lane]
    rw [u,v]
    simp only [width,head,Bool.false_eq_true,if_false]
    simp
    rw [lane]
    have hu := lane_pos a (b+1)
    have hv := lane_pos (a+1) b
    omega
  cases a <;> cases b <;> simp [width,head,above,beside,lane,right_zero] <;> split <;> omega

theorem distinct_branches (x y : Normal n)
    (a : After top x (upAt x.2) y) (b : After top x (leftAt x.2) y) : False := by
  have eq : upAt x.2=leftAt x.2 :=
    a.2.branch b.2 a.1 b.1 (up_level _) (left_level _)
  have e := congrArg Prod.fst eq
  simp [upAt,leftAt] at e
  omega

theorem root_apart (x y : Normal n) (same : RootRay top x y)
    (a : After top x (upAt x.2) y ∨ After top x (leftAt x.2) y) : False := by
  rcases a with b|b
  · exact b.2.lower (x:=x) (up_level _) same.1
  exact b.2.lower (x:=x) (left_level _) same.1

theorem root_count (ha : x.2.1=(k:Int)+2) (hb : x.2.2=(l:Int)+2) :
    Count (RootRay top x) (head top k l) := by
  unfold head
  split
  next h =>
    apply (Count.single x).matching
    intro y
    exact ⟨fun p => p.1,fun same => ⟨same,fun t => by
      have := h t
      exact Prod.ext (by simp;omega) (by simp;omega)⟩⟩
  next h =>
    apply Count.none
    intro y p
    apply h
    intro t
    have e := p.2 t
    rw [e] at ha hb
    simp only at ha hb
    omega

theorem ray_count (top : Bool) (ok : Filled n x)
    (ha : x.2.1=(k:Int)+2) (hb : x.2.2=(l:Int)+2) :
    Count (Ray top x) (width top k l) := by
  generalize size : k+l=m
  induction m using Nat.strongInductionOn generalizing x k l with
  | ind m ih =>
    have solid : Belt.Solid n x := ok
    have inside := ok.1.blank
    have a : Count (After top x (upAt x.2)) (above top k l) := by
      unfold above
      split
      next z =>
        apply Count.none
        intro y p
        have impossible : Quad (upAt x.2) := p.2.origin
        simp only [Quad,upAt] at impossible
        omega
      next pos =>
        have good := solid.take (show InBoard n (upAt x.2) by simp only [InBoard,upAt] at inside ⊢;omega)
          (.inr ⟨rfl,.inr (by simp [upAt])⟩)
        have h := ih (k-1+l) (by omega) (x:=Belt.next x (upAt x.2)) (k:=k-1) (l:=l)
          good.2 (by change x.2.1-1=_; omega) hb rfl
        exact h.matching fun _ => ⟨fun h => h.2,fun h => ⟨good.1,h⟩⟩
    have b : Count (After top x (leftAt x.2)) (beside top k l) := by
      unfold beside
      split
      next z =>
        apply Count.none
        intro y p
        have impossible : Quad (leftAt x.2) := p.2.origin
        simp only [Quad,leftAt] at impossible
        omega
      next pos =>
        have good := solid.take (show InBoard n (leftAt x.2) by simp only [InBoard,leftAt] at inside ⊢;omega)
          (.inl ⟨rfl,.inr (by simp [leftAt])⟩)
        have h := ih (k+(l-1)) (by omega) (x:=Belt.next x (leftAt x.2)) (k:=k) (l:=l-1)
          good.2 ha (by change x.2.2-1=_; omega) rfl
        exact h.matching fun _ => ⟨fun h => h.2,fun h => ⟨good.1,h⟩⟩
    rw [roll]
    have all := (root_count ha hb).union (a.union b (distinct_branches x)) (root_apart x)
    exact all.matching fun _ => ray_split (by unfold Quad;omega)

#print axioms ray_count
end Geo.Basin.Tiny
