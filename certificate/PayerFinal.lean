-- SPDX-License-Identifier: MIT
-- 同一组盘触发所有严格前缀。预算包含普通模式投影、逆序、逐标签换位试验。
-- 真实问题仍是右下角空格的标准滑块拼图，仅启发函数使用松弛。
import PayerMix
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {n q k m b r L g a : Nat} {x S u : Normal n} {H : Normal n → Nat}

theorem allowed (windows : Doors n k u) (rev : Verified n u) (small : b<k)
    (passes : Exams n r u (wallet n u (rowGoal n))) : Permitted n b r u (score n u) :=
  ⟨Nat.le_refl _,_,wallet_size _ _ _,windows.cover small,rev.inversions_ok,passes⟩

theorem optimal_prefix (cert : Permitted n b r u (score n u))
    (p : Walk (RealEdge n) S g x) (z : Walk (RealEdge n) x a u)
    (bill : g+a+score n u=score n S) :
    Permitted n b r x (score n x) ∧ jointAll n b r x=score n x ∧ score n x=a+score n u := by
  have left : score n S≤score n x+g :=
    md_walk (clean_labels n) (complete_labels n) p (rowGoal n)
  have right : score n x≤score n u+a :=
    md_walk (clean_labels n) (complete_labels n) z (rowGoal n)
  have eq : score n x=a+score n u := by omega
  have ok : Permitted n b r x (score n x) := by rw [eq];exact cert.follow z
  exact ⟨ok,joint_equal ok,eq⟩

theorem Panels.start (family : Panels n q k m S) (small : b<k) (narrow : r<m) :
    Permitted n b r S (score n S) := by
  obtain ⟨_,_,_,_,_,good⟩ := family
  obtain ⟨route,_,_,_,windows,v,tests⟩ := good ⟨0,positive _⟩
  obtain ⟨d,path,pay⟩ := route.2.2.2.2
  exact (optimal_prefix (allowed windows v small (tests r narrow)) .root path (by omega)).1

theorem Panels.force (family : Panels n q k m S) (small : b<k) (narrow : r<m)
    (pos : 0<L) (ok : Checkable n b r L H) :
    Forced n (multiplicity q) L (score n S+2) S H := by
  obtain ⟨_,opt,_,out,inj,good⟩ := family
  have diff : S≠rowGoal n :=
    fun eq => Nat.not_succ_le_zero _ (opt.2 0 (by rw [eq];exact .root))
  apply force_strict (positive _) pos diff opt ok.admissible ok.1 out inj
  intro i
  obtain ⟨route,_,_,_,windows,v,tests⟩ := good i
  obtain ⟨d,path,pay⟩ := route.2.2.2.2
  have cert := allowed windows v small (tests r narrow)
  exact ⟨_,strict_to path .root (fun x a p => ok.2 x _ (cert.follow p)) (by omega) pos⟩

-- 两个宽度分别控制保留精确空格的 PDB 和全标签换位试验。后者甚至可以允许 r≥b。
theorem all_estimates (big : 512≤n) :
    let q := n/256
    ∃ S, Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Panels n q (Comb.slots n q) (Comb.capacity n q) S ∧
      ∀ b r,b<Comb.slots n q → r<Comb.capacity n q →
        jointAll n b r S=score n S ∧
        Forced n (multiplicity q) 1 (score n S+2) S (jointAll n b r) ∧
        ∀ L, 0<L →
          (∀ H,Checkable n b r L H → Forced n (multiplicity q) L (score n S+2) S H) ∧
          (2≤b → ∀ (plan : Plans n) (pick : Choices n) (guard : Picks n),
            (∀ x,Allocated (plan x) b L) → (∀ x d,AxisPrice (pick x d) d b L) →
            (∀ x d,(guard x d).length≤r) →
            mixture n L plan pick guard S=L*score n S ∧
            Forced n (multiplicity q) L (score n S+2) S (mixture n L plan pick guard)) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨S,data,h⟩ := Comb.collected two fit
  refine ⟨S,data,h,?_⟩
  intro b r small narrow
  have cert := h.start small narrow
  refine ⟨joint_equal cert,h.force small narrow (by decide) (joint_check n b r),?_⟩
  intro L pos
  refine ⟨fun _ ok => h.force small narrow pos ok,?_⟩
  intro hb plan pick guard pay side limit
  exact ⟨mixture_eq cert hb plan pick guard pay side limit,
    h.force small narrow pos (mixture_check hb plan pick guard pay side limit)⟩

theorem one_width (big : 512≤n) :
    ∃ S, Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
      ∀ b,35*b<n*n →
        jointAll n b b S=score n S ∧
        Forced n (multiplicity (n/256)) 1 (score n S+2) S (jointAll n b b) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨low,cmp⟩ := Comb.supply two fit
  obtain ⟨S,data,_,all⟩ := all_estimates big
  refine ⟨S,data.2.1,?_⟩
  intro b small
  obtain ⟨same,forced,_⟩ := all b b (by omega) (by omega)
  exact ⟨same,forced⟩

#print axioms allowed
#print axioms optimal_prefix
#print axioms Panels.force
#print axioms all_estimates
#print axioms one_width
end Geo.Axis
