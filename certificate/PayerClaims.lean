-- SPDX-License-Identifier: MIT
-- 单一盘面同时具有指数下界、可读的置换中途盘、负价分摊下界和跨界单牌验优。
-- 用自然数不等式明确三次距离和按输入位数计的指数。上部封顶的论证同 GeoJoint。
import PayerSignedTight
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.PDB
open Axis
set_option maxHeartbeats 1600000
variable {n q k r b L N g m a : Nat} {x S u : Normal n}

theorem scale (big : 512≤n) (data : Family n k (multiplicity (n/256)) (depth (n/256)) S) :
    n^3≤384^3*(score n S+2) ∧ score n S+2≤2*n^3 := by
  let q := n/256
  let D := score n S+2
  have low : depth q≤D := by
    obtain ⟨_,_,_,_,_,_,good⟩ := data
    obtain ⟨path,far,_⟩ := good ⟨0,positive _⟩
    obtain ⟨_,_,eq⟩ := path.2.2.2.2
    dsimp [q,D]
    omega
  have high : D≤(n*n-1)*(2*(n-1))+2 := Nat.add_le_add_right (score_ceiling data.1) _
  have h : n≤384*q := by dsimp only [q]; omega
  have a := Nat.mul_le_mul (Nat.mul_le_mul h h) h
  have p : q*q*q≤D :=
    Nat.le_trans (Nat.mul_le_mul_left (q*q) (show q≤4*q+2 by omega)) low
  have f : (384*q)*(384*q)*(384*q)=384^3*(q*q*q) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    ac_rfl
  rw [f] at a
  have z := Nat.mul_le_mul_left (n*n-1) (show 2*(n-1)≤2*n by omega)
  have t : n*n*(2*n)=2*n^3 := by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
    ac_rfl
  have c := Nat.mul_le_mul_left n (show 1≤n by omega)
  have h2 := Nat.add_mul (n*n-1) 1 (2*n)
  rw [show n*n-1+1=n*n by omega,Nat.one_mul,t] at h2
  rw [show n^3=n*n*n by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]] at *
  exact ⟨Nat.le_trans a (Nat.mul_le_mul_left _ p),by dsimp [D] at high;omega⟩

-- 不只在一条指定路径上成立。对所选每个中途盘，任何不绕行的分解都满足同样的等式。
theorem interval (route : Route n S u) (cert : Permitted n b r u (score n u))
    (first : Walk (RealEdge n) S g x) (last : Walk (RealEdge n) x a u)
    (eq : g+a+score n u=score n S) :
    Exact (RealEdge n) S x g ∧ Exact (RealEdge n) x (rowGoal n) (score n x+2) ∧
    g+score n x=score n S ∧ jointAll n b r x=score n x := by
  obtain ⟨_,value,endcost⟩ := optimal_prefix cert first last eq
  obtain ⟨_,_,optimal,atU,_⟩ := route
  have finish : Walk (RealEdge n) x (score n x+2) (rowGoal n) := by
    rw [endcost,Nat.add_assoc]
    exact last.join atU.1
  refine ⟨⟨first,?_⟩,⟨finish,?_⟩,by omega,value⟩
  · intro m path
    have := optimal.2 _ (path.join finish)
    omega
  intro m path
  have := optimal.2 _ (first.join path)
  omega

def Slice (n q k m : Nat) (S : Normal n) :=
  ∃ M : Fin (multiplicity q) → Normal n,
    (∀ i j,M i=M j → i=j) ∧
    ∀ i,(M i).2=(1,1) ∧ depth q≤score n (M i) ∧
      ∃ d,Walk (RealEdge n) S d (M i) ∧ d+score n (M i)=score n S ∧
      ∀ b r,b<k → r<m → ∀ x g a,Walk (RealEdge n) S g x → Walk (RealEdge n) x a (M i) →
        g+a=d → Exact (RealEdge n) S x g ∧ Exact (RealEdge n) x (rowGoal n) (score n x+2) ∧
        g+score n x=score n S ∧ jointAll n b r x=score n x

theorem slice (panels : Panels n q k m S) : Slice n q k m S := by
  obtain ⟨_,_,_,M,uniq,all⟩ := panels
  refine ⟨M,uniq,?_⟩
  intro i
  obtain ⟨route,low,blank,_,windows,rev,tests⟩ := all i
  obtain ⟨d,w,price⟩ := route.2.2.2.2
  refine ⟨blank,low,d,w,price,?_⟩
  intro b r small narrow x g a first last eq
  exact interval route (allowed windows rev small (tests r narrow)) first last (by omega)

def Bounds (n q : Nat) (S : Normal n) :=
  ∀ b r,b<Comb.slots n q → r<Comb.capacity n q →
    jointAll n b r S=score n S ∧
    Forced n (multiplicity q) 1 (score n S+2) S (jointAll n b r) ∧
    ∀ L,0<L →
      (∀ H,Checkable n b r L H → Forced n (multiplicity q) L (score n S+2) S H) ∧
      Wind.Universal n b r L S ∧ (1≤b → Drift.General n b r L S)

theorem bounds (big : 512≤n) (h : Panels n (n/256) (Comb.slots n (n/256))
    (Comb.capacity n (n/256)) S) : Bounds n (n/256) S := by
  intro b r small narrow
  have cert := h.start small narrow
  refine ⟨joint_equal cert,h.force small narrow (by decide) (joint_check n b r),?_⟩
  intro L pos
  have hard := fun (H : Normal n → Nat) (ok : Checkable n b r L H) => h.force small narrow pos ok
  refine ⟨hard,?_,?_⟩
  · intro plan paid
    have raw := Wind.priced_check r plan paid
    refine ⟨Wind.same cert raw (Nat.le_max_left _ _),hard _ raw,?_⟩
    intro hb pick guard side size
    have more := Wind.aggregate_check hb plan pick guard paid side size
    exact ⟨Wind.same cert more (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),hard _ more⟩
  intro hb
  apply Drift.widen (by omega)
  intro menu pay
  have raw := Drift.simple r hb menu pay
  refine ⟨Wind.same cert raw (Nat.le_max_left _ _),hard _ raw,?_⟩
  intro hb sel guard fee size
  have more := Drift.complex hb menu sel guard pay fee size
  exact ⟨Wind.same cert more (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),hard _ more⟩

theorem complete (big : 512≤n) :
    let q := n/256
    let k := Comb.slots n q
    let m := Comb.capacity n q
    2^(inputBits n)≤(multiplicity q)^6193152 ∧ n*n≤35*k ∧ k≤m ∧
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=Comb.corner n 0 0 ∧
      S.2=(Nest.edge q,3) ∧ Family n m (multiplicity q) (depth q) S ∧ Slice n q k m S ∧
      (n^3≤384^3*(score n S+2) ∧ score n S+2≤2*n^3) ∧
      Bounds n q S ∧ Cut.Sharp n (Cut.wall n) p S ∧
      Cut.Stops n S (score n S+2) (Cut.sum n (Cut.wall n) p) := by
  obtain ⟨S,p,home,data,panels,sharp,_⟩ := Cut.divide big
  obtain ⟨low,cmp⟩ := Comb.supply (n:=n) (q:=n/256) (by omega) (by omega)
  exact ⟨bit_growth big,low,cmp,S,p,home,panels.2.2.1,data,slice panels,scale big data,
    bounds big panels,sharp,Cut.no_scan sharp⟩

#print axioms scale
#print axioms interval
#print axioms slice
#print axioms bounds
#print axioms complete
end Geo.PDB
