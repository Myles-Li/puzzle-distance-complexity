-- SPDX-License-Identifier: MIT
-- 抽象调用网对外接口。根出端和回根入端均记 none。
import MDFRoute
import TRVBEnum
namespace MDFlow
open DirectedTRVB Port

structure Net (T C : Type) where
  taps : Enum T
  clocks : Enum C
  wire : Wire T C
  reverse : Wire T C
  left : ∀ p, reverse (wire p)=p
  right : ∀ p, wire (reverse p)=p
  guard : T

def Before {A : Type} (x y : A) (xs : List A) : Prop :=
  ∃ a b : List A, xs=a++x::b ∧ y∈b

structure Valid {T C : Type} (N : Net T C) (ρ : T → Bool) (xs : List (Port T C)) : Prop where
  route : Route N.wire ρ xs
  clean : Apart xs
  every : ∀ i, i∈xs
  call : ∀ t, Before (tap t (ρ t)) (back t) xs
  test : ∀ c, Before (clock c false) (clock c true) xs

def Possible {T C : Type} (N : Net T C) (b : Bool) : Prop :=
  ∃ ρ xs, Valid N ρ xs ∧ ρ N.guard=b

-- 模式固定，首尾电线和门内跳转就确定全部访问顺序。
theorem Valid.unique {T C : Type} {N : Net T C} {ρ : T → Bool} {xs ys : List (Port T C)}
    (h : Valid N ρ xs) (k : Valid N ρ ys) : xs=ys := h.route.unique k.route

#print axioms Valid.unique
end MDFlow
