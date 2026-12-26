/-
SPDX-License-Identifier: MIT
上下三行带互不覆盖。记录中点在每一个原始带格上的位置函数。
退回后以输入格为自变量给出统一的终点变换，图案编码不出现在此变换中。
-/
import LoomRoute
open Belt ClearRows Parking OptimalSearch
namespace Loom.Route
set_option maxHeartbeats 1100000
variable {T : Type} {d : Data T} {a : Int} {r m : Nat} {x y u v : Box T}
  {F : XY → XY} {s : Supply d r} {c : Nat → Pick r}

def Lower (a : Int) (z : XY) := a-1≤z.1 ∧ 1<z.2
def Fixed (a : Int) (F : XY → XY) := ∀ z, ¬Lower a z → F z=z
def Guard (a : Int) (x y : Box T) :=
  ∀ i, (x.1 i).1<a-1 → 1<(x.1 i).2 → y.1 i=x.1 i

def Lanes (d : Data T) (a : Int) (m : Nat) :=
  ∀ t : Nat, t<m → Range d (a+3*(t:Int)) (d.n/64)

def Archive (s : Supply d r) (a : Int) (m : Nat) (c : Nat → Pick r) (x y : Box T) :=
  ∀ t : Nat, t<m → ∃ R : Range d (a+3*(t:Int)) (d.n/64),
    ∀ i, Zone (a+3*(t:Int)) (x.1 i) →
      y.1 i = (s _ R).before (c t) (x.1 i)

theorem Lanes.first (h : Lanes d a (m+1)) : Range d a (d.n/64) := by
  simpa using h 0 (by omega)

theorem Lanes.tail (h : Lanes d a (m+1)) : Lanes d (a+3) m := by
  intro t ht
  rw [show a+3+3*(t:Int) = a+3*(↑(t+1:Nat):Int) by omega]
  exact h (t+1) (by omega)

theorem Fixed.column (p : Fixed a F) : Column F := by
  intro z h
  exact p z (by unfold Lower; omega)

theorem Fixed.upper (p : Fixed (a+3) F) {z : XY} (h : Zone a z) : F z=z := by
  exact p z (by unfold Zone at h; unfold Lower; omega)

def combine (strip : Strip d a r) (F : XY → XY) : XY → XY :=
  fun z => if Zone a z then strip.after z else F z

theorem Fixed.combine (p : Fixed (a+3) F) (strip : Strip d a r) :
    Fixed a (Route.combine strip F) := by
  intro z no
  unfold Lower at no
  rw [Route.combine,if_neg (by unfold Zone; omega)]
  exact p z (by unfold Lower; omega)

-- 下层不能把别处的牌送入已存档的上层格，否则会与该格原有的牌重合。
theorem stays_out (p : Fixed (a+3) F) (ok : Solid d.n y) (full : Solid d.n v)
    (blank : y.2=(a,1)) (map : Mapped F y v) (i : T) (no : ¬Zone a (y.1 i)) :
    ¬Zone a (v.1 i) := by
  intro inside
  have away : v.1 i≠y.2 := by
    intro eq
    rw [eq,blank] at inside
    unfold Zone at inside
    omega
  obtain ⟨j,hj⟩ := ok.2 _ (full.1.labeled i) away
  have same : v.1 j=v.1 i := by rw [map.2,hj,p.upper inside]
  have eq := full.1.unique _ _ same
  subst j
  exact no (hj.symm ▸ inside)

-- 准备下一层时只需保持其三行且列号大于一的格。
theorem later (stack : Stack d x a (d.n/64) (m+1)) (ok : Solid d.n x)
    (blank : x.2=(a,1)) (valid : Solid d.n (descend y a 3))
    {strip : Strip d a r} {code : Pick r} (map : ∀ i, y.1 i=strip.before code (x.1 i)) :
    Stack d (descend y a 3) (a+3) (d.n/64) m := by
  intro t ht
  obtain ⟨R,G⟩ := stack (t+1) (by omega)
  rw [show a+3*(↑(t+1:Nat):Int)=a+3+3*(t:Int) by omega] at R G
  refine ⟨R,ready_preserved R ok valid (by rw [blank]) G ?_⟩
  intro i r j low hi far atI
  have eq : y.1 i=(r,j) := by
    rw [map,atI,strip.lock _ _ (by simp only [Zone]; omega)]
  rw [down_fixed _ _ _ _ (by rw [eq]; dsimp only; omega),eq]

theorem lift_guard {strip : Strip d a r} {code : Pick r}
    (map : ∀ i, y.1 i=strip.before code (x.1 i)) (tail : Guard (a+3) (descend y a 3) u) :
    Guard a x u := by
  intro i low far
  have eq : y.1 i=x.1 i := by rw [map,strip.lock _ _ (by unfold Zone; omega)]
  have downEq : (descend y a 3).1 i=x.1 i := by
    rw [down_fixed _ _ _ _ (by rw [eq]; omega),eq]
  rw [tail _ (by rw [downEq]; omega) (by rw [downEq]; exact far),downEq]

theorem lift_archive (R : Range d a (d.n/64))
    (map : ∀ i, y.1 i=(s a R).before (c 0) (x.1 i))
    (guard : Guard (a+3) (descend y a 3) u)
    (tail : Archive s (a+3) m (fun t => c (t+1)) (descend y a 3) u) :
    Archive s a (m+1) c x u := by
  intro t ht
  cases t with
  | zero =>
    rw [show a+3*(↑(0:Nat):Int)=a by omega]
    refine ⟨R,?_⟩
    intro i zone
    have stored : Zone a (y.1 i) := by rw [map]; exact (s a R).keep _ _ zone
    unfold Zone at stored
    have stay := down_fixed y a 3 i (by omega)
    rw [guard _ (by rw [stay]; omega) (by rw [stay]; omega),stay,map]
  | succ t =>
    rw [show a+3*(↑(t+1:Nat):Int)=a+3+3*(t:Int) by omega]
    obtain ⟨R',read⟩ := tail t (by omega)
    refine ⟨R',?_⟩
    intro i zone
    have eq : y.1 i=x.1 i := by
      rw [map,(s a R).lock _ _ (by unfold Zone at *; omega)]
    have downEq : (descend y a 3).1 i=x.1 i := by
      rw [down_fixed _ _ _ _ (by rw [eq]; unfold Zone at zone; omega),eq]
    have e := read i (by rw [downEq]; exact zone)
    rw [downEq] at e
    exact e

#print axioms stays_out
#print axioms later
#print axioms lift_archive
end Loom.Route
