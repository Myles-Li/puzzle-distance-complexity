-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterPatch
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {f : XY → XY}

theorem commute {s : Int} (fixed : ∀ v,s≤v.1 → f v=v)
    (row : ∀ v,(f v).1=v.1) (sa : s≤a.1) (sb : s≤b.1) (v : XY) :
    swapAt a b (f (swapAt b a v))=f v := by
  by_cases va : v=a
  · subst v
    by_cases eb : a=b
    · subst b;simp [swapAt,fixed _ sa]
    simp [swapAt,eb,Ne.symm eb,fixed _ sa,fixed _ sb]
  by_cases vb : v=b
  · subst v
    simp [swapAt,va,Ne.symm va,fixed _ sa,fixed _ sb]
  have na : f v≠a := by
    intro eq
    have vx : s≤v.1 := by rw [←row v,eq];exact sa
    exact va ((fixed v vx).symm.trans eq)
  have nb : f v≠b := by
    intro eq
    have vx : s≤v.1 := by rw [←row v,eq];exact sb
    exact vb ((fixed v vx).symm.trans eq)
  simp [swapAt,va,vb,na,nb]

theorem carry {s : Int} (fixed : ∀ v,s≤v.1 → f v=v)
    (row : ∀ v,(f v).1=v.1) (sa : s≤a.1) (ha : InBoard n a)
    (act : Effect n a a f) (sb : s≤b.1) (hb : InBoard n b) (edge : Adj a b) :
    Effect n b b f := by
  have rev : Adj b a := by unfold Adj at *;omega
  have h := ((hop ha rev).after act).after (hop hb edge)
  rw [show (fun z => swapAt a b (f (swapAt b a z)))=f from funext (commute fixed row sa sb)] at h
  exact h

theorem send {s : Int} (fixed : ∀ v,s≤v.1 → f v=v)
    (row : ∀ v,(f v).1=v.1) (sa : s≤a.1) (ha : InBoard n a)
    (act : Effect n a a f) : Effect n (n,n) (n,n) f := by
  have perform (k : Nat) (v : XY) (sv : s≤v.1) (hv : InBoard n v)
      (ef : Effect n v v f) (cap : 2*(n:Int)≤v.1+v.2+k) :
      Effect n (n,n) (n,n) f := by
    induction k generalizing v with
    | zero =>
      have endp : v=((n:Int),(n:Int)) := by
        unfold InBoard at hv
        apply Prod.ext <;> simp only <;> omega
      rwa [endp] at ef
    | succ k ih =>
      have grow := fun {b} => carry fixed row sv hv ef (b:=b)
      unfold InBoard at hv
      by_cases ax : v.1<(n:Int)
      · have good : InBoard n (v.1+1,v.2) := by simp only [InBoard];omega
        exact ih _ (by dsimp;omega) good (grow (by dsimp;omega) good (by simp [Adj])) (by dsimp;omega)
      by_cases ay : v.2<(n:Int)
      · have good : InBoard n (v.1,v.2+1) := by simp only [InBoard];omega
        exact ih (v.1,v.2+1) sv good (grow (b:=(v.1,v.2+1)) sv good (by simp [Adj])) (by dsimp;omega)
      have endp : v=((n:Int),(n:Int)) := by apply Prod.ext <;> simp only <;> omega
      rwa [endp] at ef
  exact perform (2*n) a sa ha act (by unfold InBoard at ha;omega)

theorem remote {r j : Int} (fit : 1≤r ∧ r+2≤n ∧ 1≤j ∧ j+1≤n) :
    Effect n (n,n) (n,n) (pair r j) := by
  apply send (s:=r+2) _ _ (by simp) _ (patch fit)
  · intro v high
    simp [pair,show ¬v.1≤r+1 by omega]
  · intro v
    unfold pair
    repeat' split
    all_goals rfl
  · simp only [InBoard];omega

#print axioms carry
#print axioms send
#print axioms remote
end Geo.Roster
