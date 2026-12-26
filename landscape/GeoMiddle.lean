/-
SPDX-License-Identifier: MIT
把逐牌费用接到标准行序盘。两段费用之和等于末盘的曼哈顿和，
故每一个中点都在同一对输入盘之间的最短路上。
-/
import GeoMetric
import GeoPerm
import GeoShell
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
set_option maxHeartbeats 1200000
variable {n q N : Nat} {S u : Normal n} {mid stop : XY} {out f g : Flow}

def imageBoard (n : Nat) (z : XY) (f : Flow) : Normal n :=
  (fun i => (f ((rowGoal n).1 i)).pos,z)

def Geodesic (n : Nat) (S u : Normal n) :=
  ∃ g h, Walk (RealEdge n) S g u ∧ Walk (RealEdge n) u h (rowGoal n) ∧
    g+h = score n S ∧ 0<h

def Cloud (n N : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S) ∧
  ∃ M : Fin N → Normal n, (∀ i j, M i=M j → i=j) ∧
    ∀ i, Filled n (M i) ∧ Geodesic n S (M i)


theorem exact_link (pos : 0<n) (first : Sound n (n,n) mid f) (second : Sound n mid stop g)
    (diff : mid≠((n:Int),(n:Int))) (same : ∀ v, compose f g v=out v)
    (cost : ∀ v, (out v).cost=md v (out v).pos) :
    Filled n (imageBoard n stop out) ∧ Filled n (imageBoard n mid f) ∧
      Geodesic n (imageBoard n stop out) (imageBoard n mid f) := by
  let t := rowGoal n
  obtain ⟨u,ok,blank,mapU,a⟩ := first (labels n) (clean_labels n) (complete_labels n)
    t (goal_full pos) rfl
  obtain ⟨v,valid,endp,mapV,b⟩ := second (labels n) (clean_labels n) (complete_labels n)
    u ok blank
  have eqU : u=imageBoard n mid f := Prod.ext (funext mapU) blank
  have eqV : v=imageBoard n stop out := by
    refine Prod.ext ?_ endp
    funext i
    change v.1 i=(out (t.1 i)).pos
    rw [mapV,mapU,←same]
    rfl
  rw [←eqU,←eqV]
  have totalCost : weight (rowGoal n) v =
      fun i => (f (t.1 i)).cost + (g (u.1 i)).cost := by
    funext i
    rw [mapU]
    change md (t.1 i) (v.1 i) = (compose f g (t.1 i)).cost
    rw [same,cost,eqV]
    rfl
  refine ⟨valid,ok,_,_,reverse_path b,reverse_path a,?_,?_⟩
  · rw [score,manhattan,totalCost,total_add,Nat.add_comm]
  · have nonzero {k : Nat} (w : Walk (RealEdge n) t k u) : 0<k := by
      cases w with
      | root => exact False.elim (diff blank.symm)
      | snoc => exact Nat.succ_pos _
    exact nonzero a

def sample (q j : Nat) (i : Fin q) : XY :=
  (3+8*(j:Int)+1,144*(q:Int)+1+4*(i.val:Int))

def stored (q j : Nat) (i : Fin q) : XY :=
  (3+8*(j:Int)+2,140*(q:Int)+4*(i.val:Int))

theorem sample_has_label (two : 2≤q) (fit : 256*q≤n) {j : Nat} (hj : j<q) (i : Fin q) :
    ∃ v, (rowGoal n).1 v=sample q j i := by
  have hi := i.isLt
  apply (goal_full (n:=n) (by omega)).2
  · simp only [sample,InBoard]
    omega
  · intro eq
    have r := congrArg Prod.fst eq
    simp only [sample,rowGoal] at r
    omega

def Readable (n q : Nat) (p : Nat → Perm q) (u : Normal n) :=
  ∀ j, j<q → ∀ i : Fin q, ∀ v, (rowGoal n).1 v=sample q j i →
    u.1 v=stored q j ((p j).to i)

theorem distinguish (two : 2≤q) (fit : 256*q≤n) {k h : Fin (multiplicity q)}
    (left : Readable n q (layers q k) u) (right : Readable n q (layers q h) u) : k=h := by
  apply Fin.ext
  apply layers_inj (q:=q) (p:=q) k.isLt h.isLt
  intro j hj i
  obtain ⟨v,hv⟩ := sample_has_label two fit hj i
  have eq := (left j hj i v hv).symm.trans (right j hj i v hv)
  have col := congrArg Prod.snd eq
  simp only [stored] at col
  exact Fin.ext (by omega)

theorem cloud (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S := by
  obtain ⟨stop,out,paths⟩ := net
  let S := imageBoard n stop out
  have one (k : Fin (multiplicity q)) :
      ∃ u, Filled n S ∧ Filled n u ∧ Geodesic n S u ∧ Readable n q (layers q k) u := by
    obtain ⟨mid,f,g,a,b,off,eq,cost,read⟩ := paths (layers q k)
    obtain ⟨solid,ok,w⟩ := exact_link (n:=n) (by omega) a b off eq cost
    refine ⟨imageBoard n mid f,solid,ok,w,?_⟩
    intro j hj i v hv
    change (f ((rowGoal n).1 v)).pos=_
    rw [hv]
    exact read j hj i
  obtain ⟨M,real⟩ := Classical.axiomOfChoice one
  obtain ⟨solved,_,⟨g,h,a,b,same,_⟩,_⟩ := real ⟨0,positive q⟩
  refine ⟨S,solved,⟨?_,fun _ w => score_le w⟩,M,?_,
    fun i => ⟨(real i).2.1,(real i).2.2.1⟩⟩
  · rw [←same]
    exact a.join b
  · intro i j eq
    have read := (real i).2.2.2
    rw [eq] at read
    exact distinguish two fit read (real j).2.2.2

#print axioms exact_link
#print axioms distinguish
#print axioms cloud
end Geo
