-- SPDX-License-Identifier: MIT
-- 同时保留整盘双轴双向逆序、匿名付费投影、线性冲突。联合可行预算沿所有选定路径前推。
import PayerAlbum
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.AStar.Early
namespace Geo.Axis
variable {n q b k L a D : Nat} {S x y u : Normal n} {H : Normal n → Nat}

abbrev Budget (n b : Nat) (x : Normal n) (k : Nat) :=
  Feasible project (rule n) b (inversions n (labels n) (rowGoal n)) (n-1) x (rowGoal n) k

noncomputable def globalDB (n b : Nat) (x : Normal n) :=
  Q n b (labels n) (rowGoal n) x

theorem follow (p : Walk (RealEdge n) x a y) (ok : Budget n b y k) : Budget n b x (a+k) := by
  induction p generalizing k with
  | root => rw [Nat.zero_add];exact ok
  | @snoc d u v _ e ih =>
    rw [show d+1+k=d+(k+1) by omega]
    exact ih (add_one (support_inversions n (clean_labels n) (rowGoal n)) e ok)

theorem budget_path (p : Walk (RealEdge n) x a (rowGoal n)) (b : Nat) : Budget n b x a :=
  path_feasible (support_inversions n (clean_labels n) (rowGoal n))
    (at_target n (labels n) (rowGoal n)) p b

theorem exact_budget (h : Doors n k u) (v : Verified n u) (small : b<k) :
    Budget n b u (score n u) :=
  ⟨wallet n u (rowGoal n), wallet_size n u (rowGoal n), h.cover small, v.inversions_ok⟩

theorem score_eq (x : Normal n) :
    score n x=total ((labels n).map (mdV x (rowGoal n)))+
      total ((labels n).map (mdH x (rowGoal n))) := by
  exact (wallet_size n x (rowGoal n)).symm.trans (length_cash _ _ _)

theorem match_score (bpos : 1≤b) (ok : Budget n b x (score n x)) :
    globalDB n b x=score n x :=
  Nat.le_antisymm (minimum_le ok)
    (Nat.le_trans (Nat.le_of_eq (score_eq x)) (Q_manhattan (clean_labels n) bpos ok))

theorem prefix_exact (h : Doors n k u) (v : Verified n u)
    (p : Walk (RealEdge n) S a x) (r : Walk (RealEdge n) x D u)
    (price : a+D+score n u=score n S) (small : b<k) (bpos : 1≤b) :
    globalDB n b x=score n x ∧ score n x=D+score n u := by
  have front : score n S≤score n x+a :=
    md_walk (clean_labels n) (complete_labels n) p (rowGoal n)
  have back : score n x≤score n u+D :=
    md_walk (clean_labels n) (complete_labels n) r (rowGoal n)
  have eq : score n x=D+score n u := by omega
  refine ⟨match_score bpos ?_,eq⟩
  rw [eq]
  exact follow r (exact_budget h v small)

def Reinforced (n b L : Nat) (H : Normal n → Nat) :=
  Last (RealEdge n) (rowGoal n) H L ∧
  ∀ x k, Budget n b x k → score n x≤k → H x≤L*k

theorem Reinforced.adm (ok : Reinforced n b L H) :
    Admissible (RealEdge n) H L (rowGoal n) :=
  fun x d p => ok.2 x d (budget_path p b) (score_le p)

theorem Supported.reinforced (ok : Supported n b L H) : Reinforced n b L H := by
  refine ⟨ok.1,?_⟩
  intro x k cert le
  obtain ⟨w,rfl,cover,_⟩ := cert
  exact ok.2 _ _ cover le

theorem Reinforced.path (ok : Reinforced n b L H) (h : Doors n k u) (v : Verified n u)
    (small : b<k) (p : Walk (RealEdge n) x a u) : H x≤L*(a+score n u) := by
  have back : score n x≤score n u+a :=
    md_walk (clean_labels n) (complete_labels n) p (rowGoal n)
  exact ok.2 _ _ (follow p (exact_budget h v small)) (by omega)

theorem Album.force (h : Album n q k S) (ok : Reinforced n b L H) (pos : 0<L) (small : b<k) :
    Forced n (multiplicity q) L (score n S+2) S H := by
  obtain ⟨_,opt,_,out,inj,good⟩ := h
  have diff : S≠rowGoal n :=
    fun eq => Nat.not_succ_le_zero _ (opt.2 0 (by rw [eq];exact .root))
  apply force_strict (positive _) pos diff opt ok.adm ok.1 out inj
  intro i
  obtain ⟨route,_,_,_,windows,v⟩ := good i
  obtain ⟨a,path,pay⟩ := route.2.2.2.2
  exact ⟨_,strict_to path .root (fun _ _ => ok.path windows v small) (by omega) pos⟩

theorem Album.start (h : Album n q k S) (small : b<k) (bpos : 1≤b) :
    globalDB n b S=score n S := by
  obtain ⟨_,_,_,_,_,good⟩ := h
  obtain ⟨route,_,_,_,windows,v⟩ := good ⟨0,positive _⟩
  obtain ⟨a,path,pay⟩ := route.2.2.2.2
  exact (prefix_exact windows v .root path (by omega) small bpos).1

#print axioms exact_budget
#print axioms prefix_exact
#print axioms Reinforced.adm
#print axioms Album.force
#print axioms Album.start
-- MARKER
end Geo.Axis
