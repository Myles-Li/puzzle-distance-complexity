-- SPDX-License-Identifier: MIT
import GeoInner
/-!
两遍共用边界的行带。下边界和上边界各只有一个可能受影响的入口或出口。
-/
namespace Geo

def Upward (a : Int) (f : Flow) := ∀ v, f v=⟨v,0⟩ ∨
  (a-2≤v.1 ∧ v.1<a+6 ∧ (v.1=a-2 → v.2=1) ∧
    a-2<(f v).pos.1 ∧ (f v).pos.1≤a+6 ∧ ((f v).pos.1=a+6 → (f v).pos.2=1))

def Downward (a : Int) (g : Flow) := ∀ v, g v=⟨v,0⟩ ∨
  (a-2<v.1 ∧ v.1≤a+6 ∧ (v.1=a+6 → v.2=3) ∧
    a-2≤(g v).pos.1 ∧ (g v).pos.1<a+6 ∧ ((g v).pos.1=a-2 → (g v).pos.2=3))

def Ribbon (n q : Nat) (a : Int) : Prop :=
  ∃ out : Flow, ∀ p : Perm q, ∃ f g : Flow,
    Sound n (a+6,1) (a-2,1) f ∧ Sound n (a-2,3) (a+6,3) g ∧
    Upward a f ∧ Downward a g ∧ (∀ v, compose f g v=out v) ∧
    (∀ v,(out v).cost=md v (out v).pos) ∧
    (∀ i : Fin q, (f (a+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (a+2,140*(q:Int)+4*((p.to i).val:Int)))

def Network (n q : Nat) : Prop :=
  ∃ (stop : XY) (out : Flow), ∀ p : Nat → Perm q, ∃ (mid : XY) (f g : Flow),
    Sound n (n,n) mid f ∧ Sound n mid stop g ∧ mid≠(n,n) ∧
    (∀ v, compose f g v=out v) ∧ (∀ v,(out v).cost=md v (out v).pos) ∧
    (∀ j : Nat, j<q → ∀ i : Fin q, (f (3+8*(j:Int)+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (3+8*(j:Int)+2,140*(q:Int)+4*(((p j).to i).val:Int)))

end Geo
