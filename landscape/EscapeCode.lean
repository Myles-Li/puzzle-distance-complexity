/-
SPDX-License-Identifier: MIT
每次移动由空格的行列变化编码。至多 d 步的全部不同终点少于 4^(d+1)。
这里不假设扩展顺序，也不把重复走到的盘面计为多个状态。
-/
import EscapeLength
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
namespace Geo.Basin.Breadth
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def direction (a b : XY) : Nat :=
  if a.1<b.1 then 1 else if b.1<a.1 then 2 else if a.2<b.2 then 3 else 4

theorem direction_range (a b : XY) : 1≤direction a b ∧ direction a b≤4 := by
  unfold direction
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem direction_inj (ha : Adj a b) (hb : Adj a c) (same : direction a b=direction a c) :
    b=c := by
  unfold Adj at ha hb
  unfold direction at same
  apply Prod.ext <;> repeat' first | omega | split at same

theorem edge_inj (e : RealEdge n x y) (f : RealEdge n x z)
    (same : direction x.2 y.2=direction x.2 z.2) : y=z := by
  have equal := direction_inj e.2.2.1 f.2.2.1 same
  exact Prod.ext (by rw [e.2.2.2.1,f.2.2.2.1,equal]) equal

inductive Code (s : Normal n) : Nat → Normal n → Prop where
  | root : Code s 0 s
  | push {x y : Normal n} {i : Nat} (a : Code s i x) (e : RealEdge n x y) :
      Code s (4*i+direction x.2 y.2) y

theorem Code.inj (p : Code s k x) {l : Nat} (q : Code s l y) (eq : k=l) : x=y := by
  induction p generalizing l y with
  | root =>
    cases q with
    | root => rfl
    | @push a b _ _ _ => have := direction_range a.2 y.2; omega
  | @push u v id _ e ih =>
    have du := direction_range u.2 v.2
    cases q with
    | root => omega
    | @push a b j p f =>
      have dv := direction_range a.2 y.2
      have same := ih p (by omega)
      subst a
      exact edge_inj e f (by omega)

theorem encode (p : Walk (RealEdge n) s k x) :
    ∃ j, Code s j x ∧ 3*j+4≤4^(k+1) := by
  induction p with
  | root => exact ⟨0,.root,by decide⟩
  | @snoc k x y _ e ih =>
    obtain ⟨j,word,small⟩ := ih
    have := direction_range x.2 y.2
    refine ⟨_,.push word e,?_⟩
    rw [Nat.pow_succ]
    omega

theorem count {L : List (Normal n)} (distinct : Distinct L)
    (reach : ∀ x, x∈L → ∃ k, k<r ∧ Walk (RealEdge n) s k x) : L.length≤4^r := by
  have ex (i : Fin L.length) : ∃ j, Code s j (L.get i) ∧ j<4^r := by
    obtain ⟨k,lt,path⟩ := reach _ (List.get_mem L i.val i.isLt)
    obtain ⟨j,h,small⟩ := encode path
    have := Nat.pow_le_pow_right (show 0<4 by decide) lt
    exact ⟨j,h,by omega⟩
  let f := fun i => Classical.choose (ex i)
  have valid (i) : Code s (f i) (L.get i) ∧ f i<4^r := Classical.choose_spec (ex i)
  apply Ink.distinct_bound f (fun i => (valid i).2)
  intro i j e
  exact Front.get_unique distinct _ _ ((valid i).1.inj (valid j).1 e)

#print axioms count
end Geo.Basin.Breadth
