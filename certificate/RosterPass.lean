-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterOffer
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

abbrev Menu (n : Nat) := Face n → Nat

-- 一个单牌投影的状态与费用上界。
def pose (i : Number n) (c b : XY) : View n [i] := (fun _ => c,b)
def Pass (i : Number n) (f : Menu n) (c b d z : XY) (h : Nat) :=
  ∃ l, Charged (ruleD n [i]) (pose i c b) l (pose i d z) ∧ OptimalSearch.cost f l≤h

def priceX (f : Menu n) (s : Bool) := f ((none,false),s)
def priceY (f : Menu n) (s : Bool) := f ((none,true),s)
def bag (f : Menu n) := priceX f true + priceX f false + priceY f true + priceY f false

variable {i : Number n} {f : Menu n} {d e z : XY} {h w : Nat}

theorem still (i : Number n) (f : Menu n) (c b : XY) : Pass i f c b c b 0 :=
  ⟨[],.root,Nat.le_refl _⟩

theorem Pass.mono (s : Pass i f c a d b h) (le : h≤w) : Pass i f c a d b w := by
  obtain ⟨l,r,bound⟩ := s
  exact ⟨l,r,Nat.le_trans bound le⟩

theorem Pass.chain (s : Pass i f c a d b h) (t : Pass i f d b e z w) :
    Pass i f c a e z (h+w) := by
  obtain ⟨l,r,bound⟩ := s
  obtain ⟨m,q,limit⟩ := t
  refine ⟨_,r.join q,?_⟩
  unfold OptimalSearch.cost
  rw [List.map_append,Drift.join]
  exact Nat.add_le_add bound limit

theorem placed (hc : InBoard n c) (hb : InBoard n b) (off : c≠b) :
    Proper n (pose i c b).1 (pose i c b).2 := by
  refine ⟨hb,fun _ => hc,fun _ => off,?_⟩
  intro j k _
  apply Subtype.eq
  have a : j.val=i := by simpa using j.property
  have b : k.val=i := by simpa using k.property
  exact a.trans b.symm

theorem priced {z : Face n} (e : ruleD n [i] (pose i c a) z (pose i d b)) (f : Menu n) :
    Pass i f c a d b (f z) :=
  ⟨[z],.snoc .root e,by simp [OptimalSearch.cost,total]⟩

theorem aside (hc : InBoard n c) (ha : InBoard n a) (hb : InBoard n b)
    (off : c≠a) (away : c≠b) (link : Adj a b) (i : Number n) (f : Menu n) :
    Pass i f c a c b (bag f) := by
  let v : Face n := ((none,vertical a b),direction a b)
  have s : ruleD n [i] (pose i c a) v (pose i c b) := by
    refine ⟨⟨placed hc ha off,hb,link,?_,rfl,.inl rfl,?_⟩,rfl⟩
    · funext j
      simp [pose,scatter,away]
    intro j
    simp [pose,away,v]
  refine (priced s f).mono ?_
  unfold bag priceX priceY
  dsimp [v]
  cases vertical a b <;> cases direction a b <;> omega

theorem advance (ha : InBoard n a) (hb : InBoard n b) (link : Adj a b)
    (i : Number n) (f : Menu n) :
    Pass i f b a a b (f ((some i,vertical a b),direction a b)) := by
  have off : b≠a := by intro e;subst b;unfold Adj at link;omega
  apply priced
  refine ⟨⟨placed hb ha off,hb,link,?_,rfl,.inr ⟨⟨i,by simp⟩,rfl⟩,?_⟩,rfl⟩
  · funext j
    simp [pose,scatter]
  intro j
  have eq : j.val=i := by simpa using j.property
  simp [pose,eq]

#print axioms Pass.chain
#print axioms aside
#print axioms advance
end Geo.Roster
