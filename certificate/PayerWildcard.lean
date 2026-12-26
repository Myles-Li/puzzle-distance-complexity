-- SPDX-License-Identifier: MIT
-- 匿名数字也按其移动轴计费。所有投影同时服从同一个计数预算，且可随盘选择不同费率。
import PayerMosaic
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.AStar.Early
namespace Geo.Axis
variable {n b k q L a : Nat} {u x S : Normal n} {H : Normal n → Nat}

-- 对联合投影预算的任何下界均适用。额外的 score 前提也允许 b=0 时取与 MD 的最大值。
def Supported (n b L : Nat) (H : Normal n → Nat) :=
  Last (RealEdge n) (rowGoal n) H L ∧
  ∀ x w,Covers project (rule n) b x (rowGoal n) w → score n x≤w.length → H x≤L*w.length

theorem Supported.adm (ok : Supported n b L H) :
    Admissible (RealEdge n) H L (rowGoal n) := by
  intro x d path
  obtain ⟨w,len,run⟩ := path_wallet (simulate n) path
  rw [←len]
  exact ok.2 x w (common_covers run b) (by rw [len];exact score_le path)

theorem Supported.groups (ok : Eligible n b L H (fun _ => True)) : Supported n b L H := by
  refine ⟨ok.1,?_⟩
  intro x w cover bound
  obtain ⟨groups,pay,_,le⟩ := ok.2 x
  exact Nat.le_trans le (Nat.max_le.mpr ⟨Nat.mul_le_mul_left _ bound,weighted_le cover groups pay⟩)

theorem prepend {w : List (Full (Number n))}
    (cover : Covers project (rule n) b u (rowGoal n) w) (path : Walk (RealEdge n) x a u) :
    ∃ v, Covers project (rule n) b x (rowGoal n) v ∧ v.length=a+w.length := by
  obtain ⟨t,len,run⟩ := path_wallet (simulate n) path
  refine ⟨t++w,?_,by rw [List.length_append,len]⟩
  intro P small clean
  obtain ⟨s,walk,cap⟩ := cover P small clean
  refine ⟨_,(run P).join walk,?_⟩
  intro i
  rw [List.map_append,count_add,count_add]
  exact Nat.add_le_add_left (cap i) _

theorem Supported.path (ok : Supported n b L H) (h : Doors n k u) (small : b<k)
    (path : Walk (RealEdge n) x a u) : H x≤L*(a+score n u) := by
  obtain ⟨v,act,len⟩ := prepend (h.cover small) path
  rw [wallet_size] at len
  change v.length=a+score n u at len
  rw [←len]
  have p : score n x≤score n u+a :=
    md_walk (clean_labels n) (complete_labels n) path (rowGoal n)
  exact ok.2 x v act (by omega)

theorem Gallery.force (h : Gallery n q k S) (ok : Supported n b L H) (pos : 0<L) (small : b<k) :
    Forced n (multiplicity q) L (score n S+2) S H := by
  obtain ⟨_,opt,_,out,inj,good⟩ := h
  have diff : S≠rowGoal n :=
    fun eq => Nat.not_succ_le_zero _ (opt.2 0 (by rw [eq];exact .root))
  apply force_strict (positive _) pos diff opt ok.adm ok.1 out inj
  intro i
  obtain ⟨route,_,_,_,windows⟩ := good i
  obtain ⟨a,path,pay⟩ := route.2.2.2.2
  exact ⟨_,strict_to path .root (fun _ _ => ok.path windows small) (by omega) pos⟩

-- 联合最小可行预算也收匿名步。不需要各组的最小费用由同一个具体走法同时达到。
noncomputable def fullDB (n b : Nat) (x : Normal n) :=
  max (score n x) (jointDB n b x)

theorem full_supported (n b : Nat) : Supported n b 1 (fullDB n b) := by
  have upper (x : Normal n) (w : List (Full (Number n)))
      (cover : Covers project (rule n) b x (rowGoal n) w) (bound : score n x≤w.length) :
      fullDB n b x≤1*w.length := by
    rw [Nat.one_mul]
    exact Nat.max_le.mpr ⟨bound,joint_le cover (fun _ => Nat.zero_le _)⟩
  refine ⟨?_,upper⟩
  intro x _ e
  have path : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  obtain ⟨w,len,run⟩ := path_wallet (simulate n) path
  have cap := upper x w (common_covers run b) (by rw [len];exact score_le path)
  rw [len,Nat.one_mul] at cap
  exact Nat.le_antisymm cap (Nat.le_trans (Nat.le_of_eq (score_positive x e).symm)
    (Nat.le_max_left _ _))

theorem uniform (big : 512≤n) :
    let q := n/256
    ∃ S, Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Gallery n q (Comb.slots n q) S ∧
      ∀ b L,35*b<n*n → 0<L → ∀ H, Supported n b L H →
        Forced n (multiplicity q) L (score n S+2) S H := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have low := (Comb.supply two fit).1
  obtain ⟨S,data,h⟩ := Comb.landscape two fit
  refine ⟨S,data,h,?_⟩
  intro b L small pos H ok
  exact h.force ok pos (by omega)

theorem unrestricted (big : 512≤n) :
    let N := multiplicity (n/256)
    ∃ S, Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
      ∀ b,35*b<n*n →
        Forced n N 1 (score n S+2) S (fullDB n b) ∧
        ∀ L, 0<L → ∀ plan : Plans n, (∀ x,Allocated (plan x) b L) →
          Forced n N L (score n S+2) S (estimate n L plan) := by
  obtain ⟨S,data,_,all⟩ := uniform big
  refine ⟨S,data.2.1,?_⟩
  intro b small
  refine ⟨all b 1 small (by decide) _ (full_supported n b),?_⟩
  intro L pos plan pay
  exact all b L small pos _ (.groups (estimate_ok plan pay (fun _ _ _ => trivial)))

#print axioms Supported.adm
#print axioms Supported.groups
#print axioms Supported.path
#print axioms Gallery.force
#print axioms full_supported
#print axioms uniform
#print axioms unrestricted

-- MARKER
end Geo.Axis
