/-
SPDX-License-Identifier: MIT
逐行逐列线性冲突的最小点覆盖版本。冲突成环或共享牌时不能直接将边数计费。
允许每轴再取整盘逆序、动态分摊图案的最大值，最后把两轴相加。
-/
import PairCharges
open ClearRows Parking
namespace OptimalSearch.Sliding
set_option maxHeartbeats 1200000
variable {T : Type} [DecidableEq T] {n b scale k : Nat}
    {x t : Box T} {w : List (Full T)} {l : List T}

def Hits (n : Nat) (v : Bool) (x t : Box T) (selected : T → Bool) :=
  ∀ i j, Conflict n v x t i j → selected i=true ∨ selected j=true

noncomputable def coverSize (n : Nat) (v : Bool) (l : List T) (x t : Box T) :=
  minimum (fun m => ∃ f : T → Bool, Hits n v x t f ∧ (l.filter f).length=m)

noncomputable def linear (n : Nat) (v : Bool) (l : List T) (x t : Box T) :=
  total (l.map (axis v x t)) + 2*coverSize n v l x t

theorem min_cover (n : Nat) (v : Bool) (l : List T) (x t : Box T) :
    (∃ f, Hits n v x t f ∧ (l.filter f).length=coverSize n v l x t) ∧
    ∀ f, Hits n v x t f → coverSize n v l x t ≤ (l.filter f).length := by
  have any : Hits n v x t (fun _ => true) := fun _ _ _ => Or.inl rfl
  exact ⟨(minimum_spec (P:=fun m => ∃ f : T → Bool,
      Hits n v x t f ∧ (l.filter f).length=m) ⟨_,_,any,rfl⟩).1,
    fun f good => minimum_le ⟨f,good,rfl⟩⟩

def flag (v : Bool) (x t : Box T) (w : List (Full T)) (i : T) :=
  decide (axis v x t i+2 ≤ count (i,v) w)

theorem flag_hits (cover : Covers project (rule n) b x t w) (hb : 2≤b) (v : Bool) :
    Hits n v x t (flag v x t w) := by
  intro i j edge
  have hit := cover_conflict cover hb edge
  simpa [flag,edge.2.1,edge.2.2.1] using hit

theorem sum_counts (v : Bool) (d : Distinct l) (w : List (Full T)) :
    total (l.map (fun i => count (i,v) w)) ≤ axisCount v w := by
  induction w with
  | nil => exact Nat.le_of_eq (total_zero l)
  | cons a w ih =>
    rcases a with ⟨j,u⟩
    by_cases same : u=v
    · subst u
      have step := sum_shift l d j (fun i => count (i,v) ((j,v)::w))
        (fun i => count (i,v) w) (by intro i ne; simp [count,ne]) (by simp [count,Nat.add_comm])
      rw [axisCount,if_pos rfl]
      omega
    · have eq : total (l.map (fun i => count (i,v) ((j,u)::w))) =
          total (l.map (fun i => count (i,v) w)) := by
        apply total_eq_on
        intro i _
        simp [count,Ne.symm same]
      rw [axisCount,if_neg same,Nat.zero_add,eq]
      exact ih

theorem md_paid (cover : Covers project (rule n) b x t w) (hb : 1≤b)
    (d : Distinct l) (v : Bool) : total (l.map (axis v x t)) ≤ axisCount v w :=
  Nat.le_trans (total_mono _ _ l (fun i _ => cover_manhattan cover hb v i)) (sum_counts v d w)

theorem linear_paid (cover : Covers project (rule n) b x t w) (hb : 2≤b)
    (d : Distinct l) (v : Bool) : linear n v l x t ≤ axisCount v w := by
  let f := flag v x t w
  have le (i : T) : axis v x t i + (if f i then 2 else 0) ≤ count (i,v) w := by
    have := cover_manhattan cover (by omega) v i
    simp only [f,flag,decide_eq_true_eq]
    split <;> omega
  have assign := total_mono _ _ l (fun i _ => le i)
  rw [total_add,fixed_charge l f _ 2 (fun _ => rfl)] at assign
  have small : coverSize n v l x t ≤ (l.filter f).length :=
    (min_cover n v l x t).2 f (flag_hits cover hb v)
  apply Nat.le_trans _ (sum_counts v d w)
  apply Nat.le_trans _ assign
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 small) _

theorem both_axes (w : List (Full T)) : axisCount true w + axisCount false w=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases e : a.2 <;> simp [axisCount,e] <;> omega

theorem min_budget {J : Bool → Box T → Nat} {factor : Nat}
    (ok : Feasible project (rule n) b J factor x t k) :
    ∃ w : List (Full T), w.length=joint project (rule n) b J factor x t ∧
      Covers project (rule n) b x t w ∧ AxisOK J factor x w :=
  (minimum_spec (P:=Feasible project (rule n) b J factor x t) ⟨k,ok⟩).1

theorem Q_manhattan (d : Distinct l) (hb : 1≤b)
    (ok : Feasible project (rule n) b (inversions n l t) (n-1) x t k) :
    total (l.map (mdV x t))+total (l.map (mdH x t)) ≤ Q n b l t x := by
  obtain ⟨w,len,cover,_⟩ := min_budget ok
  rw [Q,←len,←both_axes]
  exact Nat.add_le_add (md_paid cover hb d true) (md_paid cover hb d false)

theorem Q_linear (d : Distinct l) (hb : 2≤b)
    (ok : Feasible project (rule n) b (inversions n l t) (n-1) x t k) :
    linear n true l x t + linear n false l x t ≤ Q n b l t x := by
  obtain ⟨w,len,cover,_⟩ := min_budget ok
  rw [Q,←len,←both_axes]
  exact Nat.add_le_add (linear_paid cover hb d true) (linear_paid cover hb d false)

-- 每一轴可采用独立的模式选择与费率。
def AxisPrice (groups : List (Group T)) (v : Bool) (b scale : Nat) :=
  (∀ g, g∈groups → g.labels.length≤b ∧ Distinct g.labels) ∧
  ∀ a, total (groups.map (fun g => charge g a)) ≤ if a.2=v then scale else 0

theorem axis_price (v : Bool) {groups : List (Group T)} (ok : AxisPrice groups v b scale)
    (cover : Covers project (rule n) b x t w) :
    total (groups.map (projected project (rule n) x t)) ≤ scale*axisCount v w := by
  have weight : total (groups.map (fun g => cost g.price (w.map (forget g.labels)))) ≤
      scale*axisCount v w := by
    clear cover
    induction w with
    | nil =>
      change total (groups.map (fun _ => 0)) ≤ scale*0
      simp [total_zero]
    | cons a w ih =>
      change total (groups.map (fun g => charge g a + cost g.price (w.map (forget g.labels)))) ≤ _
      rw [total_add,axisCount,Nat.mul_add]
      have := ok.2 a
      split <;> simp_all only [↓reduceIte,Nat.mul_one,Nat.mul_zero] <;> omega
  apply Nat.le_trans _ weight
  apply total_mono
  intro g hg
  obtain ⟨l,path,fit⟩ := cover _ (ok.1 g hg).1 (ok.1 g hg).2
  exact Nat.le_trans (minimum_le ⟨l,path,rfl⟩) (cost_counts g.price _ _ fit)

noncomputable def axisScore (n scale : Nat) (l : List T) (x t : Box T)
    (v : Bool) (groups : List (Group T)) :=
  max (scale*linear n v l x t)
    (max (scale*minimum (fun r => inversions n l t v x ≤ (n-1)*r))
      (total (groups.map (projected project (rule n) x t))))

noncomputable def jointScore (n scale : Nat) (l : List T) (t : Box T)
    (family : Box T → Bool → List (Group T)) (x : Box T) :=
  axisScore n scale l x t true (family x true) +
  axisScore n scale l x t false (family x false)

theorem jointScore_bound (d : Distinct l) (hb : 2≤b)
    (family : Box T → Bool → List (Group T))
    (paid : ∀ x v, AxisPrice (family x v) v b scale)
    (ok : Feasible project (rule n) b (inversions n l t) (n-1) x t k) :
    jointScore n scale l t family x ≤ scale * Q n b l t x := by
  obtain ⟨w,len,cover,axes⟩ := min_budget ok
  have bound (v : Bool) : axisScore n scale l x t v (family x v) ≤ scale*axisCount v w := by
    have a := Nat.mul_le_mul_left scale (linear_paid cover hb d v)
    have i := Nat.mul_le_mul_left scale
      (minimum_le (P:=fun r => inversions n l t v x ≤ (n-1)*r) (axes v))
    have g := axis_price v (paid x v) cover
    unfold axisScore
    omega
  rw [Q,←len,←both_axes,Nat.mul_add]
  exact Nat.add_le_add (bound true) (bound false)

theorem jointScore_admissible (d : Distinct l) (hb : 2≤b)
    (family : Box T → Bool → List (Group T))
    (paid : ∀ x v, AxisPrice (family x v) v b scale) :
    Admissible (RealEdge n) (jointScore n scale l t family) scale t := by
  intro x g path
  have ok := path_feasible (support_inversions n d t) (at_target n l t) path b
  exact Nat.le_trans (jointScore_bound d hb family paid ok) (Nat.mul_le_mul_left scale (minimum_le ok))

#print axioms Q_manhattan
#print axioms Q_linear
#print axioms jointScore_bound
#print axioms jointScore_admissible
end OptimalSearch.Sliding
