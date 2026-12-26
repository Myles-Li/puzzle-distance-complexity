-- SPDX-License-Identifier: MIT
-- 在任一可解盘面上，任何方向价（可带负数）都受一套逐轴非负价支配。
-- 转换不依赖盘面。允许新增单牌表，故宽度预算至少为一。
import PayerSignedSum
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n b r k L : Nat} {x : Normal n} {u : List (Real n)}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

theorem domination (ok : Ready gs b B) (hb : 1≤b) (feasible : Permitted n b r x k) :
    (∀ g,g∈gs → Least x g (signed x g)) ∧
    2*tot (signed x) gs≤(total ((rebuild gs B).map (bill x)):Int) := by
  obtain ⟨_,w,_,cover,_,exam⟩ := feasible
  obtain ⟨t,run,_⟩ := exam true [] (Nat.zero_le _)
  obtain ⟨u,_,active⟩ := paid_signs run
  have some (P : List (Number n)) (small : P.length≤b) (clean : Distinct P) :
      ∃ l,Road x P l := by
    obtain ⟨l,p,_⟩ := cover P small clean
    obtain ⟨m,_,q⟩ := oriented p
    exact ⟨m,q⟩
  have all (g) (inG : g∈gs) : ∃ l,Road x g.pattern l :=
    some _ (ok.1 g inG).1 (ok.1 g inG).2.1
  refine ⟨fun g h => (reflect active (ok.1 g h).2.1 (ok.1 g h).2.2 (all g h)).1,?_⟩
  rw [mirrored ok active all,rebuild,List.map_append,join,Int.ofNat_add,List.map_map,List.map_map]
  exact Int.add_le_add_left (combined ok active (fun i => some [i] hb (by simp [Distinct]))) _

theorem symmetrize (ok : Ready gs b B) (hb : 1≤b) :
    ∃ js : List (Group (Number n)),
      (∀ j,j∈js → j.labels.length≤b ∧ Distinct j.labels) ∧
      (∀ a,total (js.map (fun j => OptimalSearch.charge j a))=2*B a) ∧
      ∀ x k,Walk (RealEdge n) x k (rowGoal n) →
        (∀ g,g∈gs → Least x g (signed x g)) ∧
        2*tot (signed x) gs≤(total (js.map (bill x)):Int) :=
  ⟨rebuild gs B,width ok hb,assigned ok,fun _ _ p => domination ok hb (paid_walk p b 0)⟩

theorem x2 (v : Int) (m w : Nat) (upper : 2*v≤(m:Int)) (price : m≤2*w) :
    v.toNat≤w := by
  cases v with
  | ofNat a => change (2*(a:Int)≤(m:Int)) at upper;change a≤w;omega
  | negSucc _ => exact Nat.zero_le _

theorem full (hb : 1≤b) (ok : Ready gs b (fun _ => L)) (feasible : Permitted n b r x k) :
    (tot (signed x) gs).toNat≤L*k := by
  have paid : Allocated (rebuild gs (fun _ => L)) b (2*L) :=
    ⟨width ok hb,fun a => Nat.le_of_eq (assigned ok a)⟩
  have bound := (domination ok hb feasible).2
  obtain ⟨_,w,eq,cover,_⟩ := feasible
  apply x2 _ _ _ bound
  rw [←Nat.mul_assoc,←eq]
  exact weighted_le cover _ paid

theorem side {w : List (Full (Number n))} (hb : 1≤b) (d : Bool)
    (ok : Ready gs b (fun a => if a.2=d then L else 0))
    (low : score n x≤w.length)
    (cover : Covers project (rule n) b x (rowGoal n) w)
    (inv : AxisOK (inversions n (labels n) (rowGoal n)) (n-1) x w)
    (exam : Exams n r x w) : (tot (signed x) gs).toNat≤L*axisCount d w := by
  have paid : AxisPrice (rebuild gs (fun a => if a.2=d then L else 0)) d b (2*L) := by
    refine ⟨width ok hb,?_⟩
    intro a
    rw [assigned ok a]
    by_cases eq : a.2=d <;> simp [eq]
  have fea : Permitted n b r x w.length := ⟨low,w,rfl,cover,inv,exam⟩
  apply x2 _ _ _ (domination ok hb fea).2
  rw [←Nat.mul_assoc]
  exact axis_price d paid cover

#print axioms domination
#print axioms symmetrize
#print axioms full
#print axioms side
end Geo.Drift
