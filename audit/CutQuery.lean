-- SPDX-License-Identifier: MIT
-- 以选中变量的无重复表描述输入。允许对比较整体取反，常量项无需占用给定字段。
import CutApart
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {r t m s u i j k : Nat} {w : List Nat}

theorem Group.extend (p : Group r m t w) (fit : r≤m) (hi : i<r) :
    Group 0 m (t+1) (i::w) := by
  obtain ⟨len,fresh,off⟩ := p
  refine ⟨by rw [List.length_cons,len],⟨?_,fresh⟩,?_⟩
  · intro h;have := off i h;omega
  intro z hz
  rcases List.mem_cons.mp hz with h|h
  · omega
  have := off z h;omega

theorem Group.pair (p : Group r m t w) (fit : r≤m)
    (hi : i<r) (hj : j<r) (ne : i≠j) : Group 0 m (t+1+1) (i::j::w) := by
  obtain ⟨len,fresh,off⟩ := p.extend fit hj
  refine ⟨by rw [List.length_cons,len],⟨?_,fresh⟩,?_⟩
  · intro h
    have := (List.mem_cons.mp h).resolve_left ne
    have := p.2.2 i this
    omega
  intro z hz
  rcases List.mem_cons.mp hz with h|h
  · omega
  exact off z h

structure Query where
  F : Field
  G : Field
  s : Nat
  u : Nat
  m : Nat
  N : Int
  K : Int
  D : Int → Int
  b : Int

namespace Query
variable {X : Query} {L U : Int}

def side (X : Query) (w : List Nat) := X.N+value X.F X.s w
def budget (X : Query) (w : List Nat) := X.K+value X.G X.u w
def test (X : Query) (w : List Nat) := X.D (X.side w)-X.b*X.budget w

def Cross (X : Query) (t : Nat) :=
  ∀ v w, Group 0 X.m t v → Group 0 X.m (t+1) w → X.test v<X.test w

theorem capture (cross : X.Cross (t+1)) (fit : r≤X.m)
    (sel : Group r X.m t w)
    (lo : L≤X.side w+lowEnd X.F X.s r) (hi : X.side w+highEnd X.F X.s r≤U) :
    Profile X.D X.b X.F X.G X.s X.u r L U (X.side w) := by
  constructor
  · intro i pi
    have h := once (F:=X.F) (s:=X.s) pi
    unfold Within at h;omega
  · intro i j pi pj ne
    have h := twice (F:=X.F) (s:=X.s) pi pj ne
    unfold Within at h;omega
  intro i j k pi pj pk ne
  have ok := cross _ _ (sel.extend fit pi) (sel.pair fit pj pk ne)
  simp only [test,side,budget,value,Int.mul_add] at ok
  have one : X.N+(read X.F X.s i+value X.F X.s w)=X.side w+read X.F X.s i := by
    unfold side;omega
  have two : X.N+(read X.F X.s j+(read X.F X.s k+value X.F X.s w))=
      X.side w+read X.F X.s j+read X.F X.s k := by unfold side;omega
  rw [one,two] at ok
  rw [Int.mul_add]
  omega
end Query
end LiteralLength
#print axioms LiteralLength.Query.capture
