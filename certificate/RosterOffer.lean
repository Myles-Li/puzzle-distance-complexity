-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterSigned
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {i : Number n} {E : List (Number n)}

theorem fee_finite (k : Nat) (i : Number n) : Stable (offer k i) := by
  rintro ⟨tag,d⟩
  by_cases eq : tag=some i <;> cases d <;> simp [offer,fee,sign,eq] <;> omega

theorem constant {A : Type} (v : Int) (l : List A) :
    tot (fun _ => v) l=l.length*v := by
  induction l with
  | nil => simp [tot]
  | cons _ l ih => simp [tot,ih,Int.add_mul,Int.add_comm]

theorem focus (v : Int) (E : List (Number n)) (fresh : Distinct E) (i : Number n) :
    tot (fun j => if i=j then v else 0) E=if i∈E then v else 0 := by
  induction E with
  | nil => simp [tot]
  | cons a l ih =>
    by_cases eq : i=a
    · subst a
      simp [tot,ih fresh.2,fresh.1]
    simp [tot,ih fresh.2,eq]

-- 右滑时只有一张表能使用 2k。其余各表抵消一个单位的价格。
theorem sharing (ends : Ends k E) (z : Wind.Real n) :
    tot (fun g => Drift.toll g z) (E.map (offer k))≤(k:Int) := by
  rw [mapped]
  obtain ⟨⟨j,d⟩,sgn⟩ := z
  cases d
  · cases sgn
    · have eq (i : Number n) : Drift.toll (offer k i) ((j,false),false)=1 := by
        simp [Drift.toll,offer,erase,forget,fee,sign]
      simp only [eq,constant,ends.1,Int.mul_one,Int.le_refl]
    have eq (i : Number n) : Drift.toll (offer k i) ((j,false),true)=
        (if j=i then 2*(k:Int) else 0)-1 := by
      by_cases same : j=i <;> simp [Drift.toll,offer,erase,forget,fee,sign,same]
    simp only [eq]
    rw [Drift.minus,focus _ E ends.2.1,constant,ends.1]
    split <;> omega
  have eq (i : Number n) : Drift.toll (offer k i) ((j,true),sgn)=1 := by
    simp [Drift.toll,offer,erase,forget,fee]
  simp only [eq,constant,ends.1,Int.mul_one,Int.le_refl]

theorem admissible (ends : Ends k E) :
    Usable (E.map (offer k)) 1 (fun _ => k) := by
  refine ⟨?_,sharing ends⟩
  intro g mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have clean : Distinct (offer k i).pattern := by simp [offer,Distinct]
  have act : Actual n (rowGoal n) [] := by intro P _ q;simp [balance,count]
  exact ⟨Nat.le_refl _,clean,rowGoal n,_,
    (reflect act clean (fee_finite k i) ⟨[],.root⟩).1⟩

theorem high (big : 2≤n) (fit : k<n) (ends : Ends k E)
    (path : Walk (RealEdge n) (board n k) m (rowGoal n)) :
    ((k*(k*(2*(n-1))+1):Nat):Int)≤tot (signed (board n k)) (E.map (offer k)) := by
  have credit (i) (mem : i∈E) :
      ((k*(2*(n-1))+1:Nat):Int) ≤ signed (board n k) (offer k i) := by
    obtain ⟨_,_,_,_,_,exam⟩ := Axis.paid_walk path 0 0
    obtain ⟨w,run,_⟩ := exam true [] (Nat.zero_le _)
    obtain ⟨u,_,active⟩ := paid_signs run
    have clean : Distinct (offer k i).pattern := by simp [offer,Distinct]
    have best := reflect active clean (fee_finite k i) (along path [i])
    obtain ⟨l,route,eq⟩ := best.1.1
    rw [←eq]
    exact price_floor big fit ends mem route
  rw [mapped,Int.ofNat_mul]
  have bound := Drift.mono (fun _ => ((k*(2*(n-1))+1:Nat):Int))
    (fun i => signed (board n k) (offer k i)) E credit
  rw [constant,ends.1] at bound
  exact bound

#print axioms fee_finite
#print axioms sharing
#print axioms admissible
#print axioms high
end Geo.Roster
