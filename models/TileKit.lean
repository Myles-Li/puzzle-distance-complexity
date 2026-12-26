-- SPDX-License-Identifier: MIT
-- 从片号范围与图组合输入直接产生 Kit 参数。槽位朝向用 Grid.Tag 现有接口。
import TileAssembly
import GridSelect
namespace Tiles.Map
open TileCharge Coarse Upper.Forge

theorem posts_of_marked {a : Map} {m : Int} {r : Grid.Kit} {tags : Nat → Option Grid.Tag}
    (l : a.Laid m r) (marked : Grid.Marked r tags) : a.Posts r := by
  intro j u hit
  rw [marked.code,Grid.signals] at hit
  cases t : tags j with
  | none => simp [t] at hit
  | some tag =>
    simp [t] at hit
    subst u
    obtain ⟨mem,ends⟩ := marked.ends _ _ t
    rw [l.assembled] at ends
    refine ⟨mem,rfl,tag.first,tag.second,
      ⟨ends.real,ends.other,ends.distinct,ends.first,ends.second,ends.only⟩,?_⟩
    rw [l.assembled]
    rfl

-- plan 的费率只取决于 M 和 t，不依赖以后分配的微块。
structure Params where
  M : Nat
  bias : Nat
  t : Nat
  P : Nat
  Q : Bool → Nat
  rest : Junction.Tubes
  g : Junction.Net
  tags : Nat → Option Grid.Tag

namespace Params
variable {d : Params} {a : Map} {m : Nat}

def ids (d : Params) := d.P :: d.Q false :: d.Q true :: d.rest
def allowance (d : Params) := (16*(160*(d.M+1))-9)*d.t + 2901*(d.M+1)
def slack (d : Params) := d.allowance+100
def scaling (d : Params) : Grid.Scale :=
  ⟨20*d.slack,d.slack,by unfold slack; omega,Int.le_refl _⟩

def boardSize (d : Params) (m : Nat) := 20*d.slack*(65*m)+17

def kit (d : Params) (a : Map) (bank : Nat → Grid.Parts) : Grid.Kit :=
  ⟨d.M,d.bias,d.t,d.P,d.Q,d.rest,d.g,a.drawing d.P,d.scaling,bank,
    Grid.signals (a.drawing d.P) d.scaling d.tags⟩

structure Compatible (d : Params) (a : Map) : Prop where
  graph : a.Graph d.P d.Q d.g
  bias : d.bias≤1
  distinct : Junction.distinct d.ids
  total : d.ids.length=3*d.t+2
  tags : ∀ j t, d.tags j=some t → j∈d.rest ∧ a.Endpoints d.g j t.first t.second

theorem marked (h : a.Verified (m:Int) d.P d.Q) (g : d.Compatible a)
    (bank : Nat → Grid.Parts) : Grid.Marked (d.kit a bank) d.tags := by
  refine ⟨rfl,?_⟩
  intro j t e
  obtain ⟨c,f⟩ := g.tags j t e
  exact ⟨c,f.real,f.other,f.distinct,f.first,f.second,f.only,h.positive f.real⟩

theorem dimensions (g : d.Compatible a) (m : Nat) (bank : Nat → Grid.Parts) :
    Dimensions (d.kit a bank) (m:Int) (d.boardSize m) := by
  refine ⟨g.bias,g.distinct,?_,g.total,?_,?_⟩
  · change (d.allowance:Int)+100 ≤ ((d.allowance+100:Nat):Int)
    omega
  · change (20*(d.slack:Int))%4=0
    omega
  change (20*(d.slack:Int))*(65*(m:Int))+16 < ((20*d.slack*(65*m)+17:Nat):Int)
  simp only [Int.natCast_add,Int.natCast_mul]
  change 20*(d.slack:Int)*(65*(m:Int))+16 < 20*(d.slack:Int)*(65*(m:Int))+17
  omega

theorem build (h : a.Verified (m:Int) d.P d.Q) (fib : a.Fibers d.P d.Q d.rest)
    (g : d.Compatible a) (bank : Nat → Grid.Parts) :
    Spec (d.kit a bank) (d.boardSize m) ∧ Grid.Marked (d.kit a bank) d.tags := by
  have l : a.Laid (m:Int) (d.kit a bank) := ⟨h,rfl⟩
  have slots := marked h g bank
  exact ⟨l.spec fib g.graph (dimensions g m bank) (posts_of_marked l slots),slots⟩

theorem slack_bound (d : Params) : d.slack ≤ 3001*((d.M+1)*(d.t+1)) := by
  have lt : 16*(160*(d.M+1))-9 ≤ 3001*(d.M+1) := by omega
  have e := Nat.mul_le_mul_right d.t lt
  rw [Nat.mul_assoc 3001] at e
  unfold slack allowance
  rw [Nat.mul_succ (d.M+1) d.t]
  omega

theorem size_bound (d : Params) (m : Nat) :
    d.boardSize m ≤ 4000000*((d.M+1)*(d.t+1)*(m+1)) := by
  let A := (d.M+1)*(d.t+1)
  have p : 1≤A := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have t := Nat.mul_le_mul_right m (slack_bound d)
  change d.slack*m ≤ 3001*A*m at t
  rw [Nat.mul_assoc 3001] at t
  have pos := Nat.zero_le (A*m)
  change 20*d.slack*(65*m)+17 ≤ 4000000*(A*(m+1))
  rw [Nat.mul_assoc 20,Nat.mul_left_comm d.slack 65,Nat.mul_succ A]
  omega

#print axioms build
#print axioms size_bound
end Params
end Tiles.Map



