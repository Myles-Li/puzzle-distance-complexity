-- SPDX-License-Identifier: MIT
-- 一次平衡交换的两段跳跃在任一标签的任一投影中完全抵消。
-- 所以同一份真实收费记录加上方向后，适用于所有投影，不需对每个模式重新选择方向。
import PayerWindSigns
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Wind
open Axis
set_option maxHeartbeats 1200000
variable {n : Nat} {P : List (Number n)} {i : Number n} {x y X Y : Normal n}
    {s t : View n P} {a : Full (Number n)} {d : Bool}
    {w : List (Full (Number n))} {u v : List (Real n)}

def erase {n : Nat} (P : List (Number n)) (a : Real n) : Face n := (forget P a.1,a.2)

theorem oriented {l : List (Label n)} (path : Charged (rule n P) s l t) :
    ∃ m : List (Face n),m.map Prod.fst=l ∧ Charged (ruleD n P) s m t := by
  induction path with
  | root => exact ⟨[],rfl,.root⟩
  | @snoc l a b z _ e ih =>
    obtain ⟨m,rfl,r⟩ := ih
    exact ⟨m++[(z,direction a.2 b.2)],by simp,.snoc r ⟨e,rfl⟩⟩

theorem net {l : List (Face n)} (path : Charged (ruleD n P) s l t)
    (clean : Distinct P) (q : Label n) :
    balance q l=potential t q-potential s q := by
  induction path with
  | root => simp [balance,count]
  | snoc _ e ih =>
    rw [plus,ih,←displacement e clean q]
    omega

theorem project_step (e : Action n x a y) (P : List (Number n)) :
    ruleD n P (project P x) (erase P (a,direction x.2 y.2)) (project P y) := by
  obtain ⟨g,proof⟩ := simulate n x y e.1
  have eq : g.1=a.1 := by
    let j : Parking.Sub [g.1] := ⟨g.1,by simp⟩
    have move : x.1 g.1=y.2 := ((proof [g.1]).2.2.2.2.2.2 j).mpr (by simp [j,forget])
    exact e.1.1.unique _ _ (move.trans e.2.1.symm)
  have same : g=a := Prod.ext eq ((proof []).2.2.2.2.1.trans e.2.2.symm)
  exact ⟨same ▸ proof P,rfl⟩

theorem signs (run : Charged (Action n) x w y) :
    ∃ u : List (Real n),u.map Prod.fst=w ∧
      ∀ P,Charged (ruleD n P) (project P x) (u.map (erase P)) (project P y) := by
  induction run with
  | root => exact ⟨[],rfl,fun _ => .root⟩
  | @snoc w a b z _ e ih =>
    obtain ⟨u,rfl,h⟩ := ih
    refine ⟨u++[(z,direction a.2 b.2)],by simp,?_⟩
    intro P
    rw [List.map_append]
    exact .snoc (h P) (project_step e P)

theorem delta_sum {T : Type} (f g h k : T → Int)
    (eq : ∀ j, f j-g j=h j-k j) (s : List T) :
    tot f s-tot g s=tot h s-tot k s := by
  induction s with
  | nil => simp [tot]
  | cons j s ih =>
    have := eq j
    rw [tot,tot,tot,tot]
    omega

theorem balanced (same : Pair n d i x X Y y) (P : List (Number n)) (q : Label n) :
    potential (project P X) q-potential (project P x) q=
      potential (project P Y) q-potential (project P y) q := by
  rw [same.first,same.last]
  have one (c : Bool) (j : Number n) :
      track c (project P (Axis.exchange x i)) j-track c (project P x) j=
      track c (project P (Axis.exchange y i)) j-track c (project P y) j := by
    by_cases here : j=i
    · subst j
      by_cases inside : i∈P <;> simp [track,project,inside,Axis.exchange,same.same.1,same.same.2]
    by_cases inside : j∈P <;> simp [track,project,inside,Axis.exchange,here]
  obtain ⟨tag,c⟩ := q
  cases tag with
  | some j => exact one c j
  | none =>
    have sum := delta_sum (track c (project P (Axis.exchange x i))) (track c (project P x))
      (track c (project P (Axis.exchange y i))) (track c (project P y)) (one c) P
    dsimp only [potential]
    have left : (project P (Axis.exchange x i)).2=(project P (Axis.exchange y i)).2 := same.same.2
    have right : (project P x).2=(project P y).2 := same.same.1
    rw [left,right]
    omega

def Actual (n : Nat) (x : Normal n) (u : List (Real n)) :=
  ∀ P,Distinct P → ∀ q,balance q (u.map (erase P))=
    potential (project P (rowGoal n)) q-potential (project P x) q

theorem paid_signs (p : Replay n d P x w) :
    ∃ u : List (Real n),u.map Prod.fst=w ∧ Actual n x u := by
  rcases p with regular|⟨i,v,V,Y,y,f,g,h,_,same,before,during,after,rfl⟩
  · obtain ⟨u,eq,proj⟩ := signs regular.1
    exact ⟨u,eq,fun P clean q => net (proj P) clean q⟩
  obtain ⟨u,eq,proj⟩ := signs before.1
  obtain ⟨a,eq',proj'⟩ := signs during.1
  obtain ⟨b,eq'',proj''⟩ := signs after.1
  refine ⟨u++a++b,by simp [eq,eq',eq''],?_⟩
  intro P clean q
  rw [List.map_append,List.map_append,plus,plus,net (proj P) clean,net (proj' P) clean,
    net (proj'' P) clean]
  have h := balanced same P q
  omega

#print axioms oriented
#print axioms net
#print axioms signs
#print axioms balanced
#print axioms paid_signs
end Geo.Wind
