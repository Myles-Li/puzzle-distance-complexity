/-
SPDX-License-Identifier: MIT
逐轴收费、投影最短费用、重叠分数费用分配、共同预算的可采纳性。
统一分母 scale 为任意正整数。未跟踪牌在每个轴上分别等价。
-/
import Budget
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace OptimalSearch

variable {A T X : Type}

-- 自然数费用存在可行值时取真实最小值，不假设已知最小钱数。
theorem minimum_exists {P : Nat → Prop} (some : ∃ n, P n) :
    ∃ m, P m ∧ ∀ n, P n → m≤n := by
  have bounded (b : Nat) (has : ∃ n, P n ∧ n≤b) : ∃ m, P m ∧ ∀ n, P n → m≤n := by
    induction b with
    | zero =>
      obtain ⟨n,hn,le⟩ := has
      exact ⟨n,hn,fun k _ => by omega⟩
    | succ b ih =>
      by_cases q : ∃ n, P n ∧ n≤b
      · exact ih q
      obtain ⟨n,hn,le⟩ := has
      refine ⟨n,hn,?_⟩
      intro k hk
      by_cases w : k≤b
      · exact False.elim (q ⟨k,hk,w⟩)
      · omega
  obtain ⟨n,hn⟩ := some
  exact bounded n ⟨n,hn,Nat.le_refl _⟩

noncomputable def minimum (P : Nat → Prop) : Nat :=
  @dite Nat (∃ n, P n) (Classical.propDecidable _)
    (fun h => Classical.choose (minimum_exists h)) (fun _ => 0)

theorem minimum_spec {P : Nat → Prop} (has : ∃ n, P n) :
    P (minimum P) ∧ ∀ n, P n → minimum P≤n := by
  unfold minimum
  rw [dif_pos has]
  exact Classical.choose_spec (minimum_exists has)

theorem minimum_le {P : Nat → Prop} {n : Nat} (h : P n) : minimum P≤n :=
  (minimum_spec ⟨n,h⟩).2 n h

theorem exists_exact {E : X → X → Prop} {s t : X} {D : Nat} (solution : Walk E s D t) :
    ∃ C, Exact E s t C := by
  let P := fun n => Walk E s n t
  exact ⟨minimum P, minimum_spec (P:=P) ⟨D,solution⟩⟩

def cost (price : A → Nat) (l : List A) := total (l.map price)

theorem cost_cons (price : A → Nat) (a : A) (l : List A) :
    cost price (a::l) = price a + cost price l := rfl

-- 从支配的列表里划去一张与被支付标签相同的单据。
theorem pay_one [DecidableEq A] (f : A → Nat) (a : A) (w : List A)
    (present : 0<count a w) :
    ∃ v, cost f w = f a + cost f v ∧
        ∀ z, count z w = (if z=a then 1 else 0)+count z v := by
  induction w with
  | nil => simp [count] at present
  | cons x w ih =>
    by_cases eq : a=x
    · subst x
      exact ⟨w,rfl,fun _ => rfl⟩
    have h : 0<count a w := by simpa [count,eq] using present
    obtain ⟨v,amount,others⟩ := ih h
    refine ⟨x::v,?_,?_⟩
    · simp only [cost_cons,amount]
      omega
    · intro z
      simp only [count,others]
      omega

theorem cost_counts [DecidableEq A] (f : A → Nat) (l w : List A)
    (fits : ∀ a, count a l ≤ count a w) : cost f l ≤ cost f w := by
  induction l generalizing w with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h := fits a
    simp [count] at h
    obtain ⟨v,amount,others⟩ := pay_one f a w (by omega)
    have small : ∀ z, count z l ≤ count z v := by
      intro z
      have h := fits z
      rw [count,others] at h
      omega
    rw [cost_cons,amount]
    exact Nat.add_le_add_left (ih _ small) _

theorem Charged.join {R : X → A → X → Prop} {s t u : X} {w v : List A}
    (p : Charged R s w t) (q : Charged R t v u) :
    Charged R s (w++v) u := by
  induction q with
  | root => simpa using p
  | snoc _ e ih =>
    rw [← List.append_assoc]
    exact .snoc ih e

theorem Charged.cons {R : X → A → X → Prop} {s t u : X} {a : A} {v : List A}
    (e : R s a t) (p : Charged R t v u) :
    Charged R s (a::v) u :=
  Charged.join (w:=[a]) (.snoc .root e) p

-- 标签列表 P 决定投影类型，允许把 P 中牌的下标改为子类型。
variable [DecidableEq T] {Y : List T → Type}
def Simulates (E : X → X → Prop) (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop) :=
  ∀ x y, E x y → ∃ a : Full T, ∀ P,
    rule P (project P x) (forget P a) (project P y)

def Covers (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (b : Nat) (s t : X) (w : List (Full T)) :=
  ∀ P : List T, P.length≤b → Distinct P →
    ∃ l, Charged (rule P) (project P s) l (project P t) ∧ Fits P w l

structure Group (T : Type) where
  labels : List T
  price : Tag T → Nat

def charge (g : Group T) (a : Full T) := g.price (forget g.labels a)
def Allocated (groups : List (Group T)) (b scale : Nat) :=
  (∀ g, g∈groups → g.labels.length≤b ∧ Distinct g.labels) ∧
    ∀ a, total (groups.map (fun g => charge g a)) ≤ scale

noncomputable def projected (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (s t : X) (g : Group T) :=
  minimum (fun n => ∃ l, Charged (rule g.labels) (project g.labels s) l
    (project g.labels t) ∧ cost g.price l=n)

theorem total_mono (f g : A → Nat) (l : List A) (le : ∀ a, a∈l → f a≤g a) :
    total (l.map f) ≤ total (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (le a (by simp)) (ih (fun x hx => le x (by simp [hx])))

theorem total_add (f g : A → Nat) (l : List A) :
    total (l.map (fun x => f x + g x)) = total (l.map f) + total (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,total,ih]; omega

theorem total_zero (l : List A) : total (l.map (fun _ => 0))=0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]

theorem allocations (groups : List (Group T)) (w : List (Full T)) (scale : Nat)
    (paid : ∀ a, total (groups.map (fun g => charge g a)) ≤ scale) :
    total (groups.map (fun g => cost g.price (w.map (forget g.labels)))) ≤ scale*w.length := by
  induction w with
  | nil =>
    change total (groups.map (fun _ => 0)) ≤ scale*0
    rw [total_zero,Nat.mul_zero]
    exact Nat.le_refl _
  | cons a w ih =>
    change total (groups.map (fun g => charge g a + cost g.price (w.map (forget g.labels)))) ≤
      scale*(w.length+1)
    rw [total_add,Nat.mul_succ]
    have := paid a
    omega

variable {E : X → X → Prop}
variable {project : (P : List T) → X → Y P}
variable {rule : (P : List T) → Y P → Tag T → Y P → Prop}
variable {s t : X} {b scale : Nat} {w : List (Full T)}

theorem weighted_le (covers : Covers project rule b s t w)
    (groups : List (Group T)) (paid : Allocated groups b scale) :
    total (groups.map (projected project rule s t)) ≤ scale*w.length := by
  apply Nat.le_trans _ (allocations groups w scale paid.2)
  apply total_mono
  intro g hg
  obtain ⟨size,distinct⟩ := paid.1 g hg
  obtain ⟨l,path,cap⟩ := covers g.labels size distinct
  apply Nat.le_trans _ (cost_counts g.price _ _ cap)
  exact minimum_le ⟨l,path,rfl⟩

-- 任意投影集合上的真路径按同一串标签收费。
def Common (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (s t : X) (w : List (Full T)) :=
  ∀ P, Charged (rule P) (project P s) (w.map (forget P)) (project P t)

theorem common_covers (paths : Common project rule s t w) (b : Nat) :
    Covers project rule b s t w :=
  fun P _ _ => ⟨_,paths P,fun _ => Nat.le_refl _⟩

theorem path_wallet (sim : Simulates E project rule) {k : Nat} (p : Walk E s k t) :
    ∃ w : List (Full T), w.length=k ∧ Common project rule s t w := by
  induction p with
  | root =>
    exact ⟨[],rfl,fun _ => .root⟩
  | @snoc k x y _ e ih =>
    obtain ⟨w,len,sub⟩ := ih
    obtain ⟨a,proj⟩ := sim x y e
    refine ⟨w++[a],by simp [len],?_⟩
    intro P
    rw [List.map_append]
    exact .snoc (sub P) (proj P)

-- 动态选择图案及整数分摊。即使每个盘选择不同组，仍然可采纳。
theorem dynamic_admissible (sim : Simulates E project rule)
    (target : X) (family : X → List (Group T))
    (ok : ∀ x, Allocated (family x) b scale) :
    Admissible E (fun x => total ((family x).map (projected project rule x target)))
      scale target := by
  intro x k p
  obtain ⟨w,len,sub⟩ := path_wallet sim p
  rw [← len]
  exact weighted_le (common_covers sub b) (family x) (ok x)

-- 共同预算另附两个全局轴界。J 的单位可以是原始逆序数，factor 取 n-1。
def axisCount (v : Bool) : List (Full T) → Nat
  | [] => 0
  | a::w => (if a.2=v then 1 else 0)+axisCount v w

def AxisOK (J : Bool → X → Nat) (factor : Nat) (x : X) (w : List (Full T)) :=
  ∀ v, J v x ≤ factor*axisCount v w

def Feasible (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (b : Nat) (J : Bool → X → Nat) (factor : Nat) (s t : X) (k : Nat) :=
  ∃ w : List (Full T), w.length=k ∧ Covers project rule b s t w ∧ AxisOK J factor s w

noncomputable def joint (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (b : Nat) (J : Bool → X → Nat) (factor : Nat) (s t : X) :=
  minimum (Feasible project rule b J factor s t)

def Supports (E : X → X → Prop) (project : (P : List T) → X → Y P)
    (rule : (P : List T) → Y P → Tag T → Y P → Prop)
    (J : Bool → X → Nat) (factor : Nat) :=
  ∀ x y, E x y → ∃ a : Full T,
    (∀ P, rule P (project P x) (forget P a) (project P y)) ∧
    (∀ v, J v x ≤ factor*(if a.2=v then 1 else 0)+J v y)

variable {J : Bool → X → Nat} {factor k : Nat}

theorem supports_zero (sim : Simulates E project rule) (factor : Nat) :
    Supports E project rule (fun _ _ => 0) factor := by
  intro x y e
  obtain ⟨a,ok⟩ := sim x y e
  exact ⟨a,ok,fun _ => Nat.zero_le _⟩

theorem add_one (support : Supports E project rule J factor)
    {x y : X} (step : E x y) (budget : Feasible project rule b J factor y t k) :
    Feasible project rule b J factor x t (k+1) := by
  obtain ⟨a,proj,global⟩ := support x y step
  obtain ⟨w,len,paths,covered⟩ := budget
  refine ⟨a::w,by simp [len],?_,?_⟩
  · intro P hp uniq
    obtain ⟨l,p,fit⟩ := paths P hp uniq
    refine ⟨forget P a :: l, Charged.cons (proj P) p,?_⟩
    intro z
    simp only [List.map_cons,count]
    exact Nat.add_le_add_left (fit z) _
  · intro v
    rw [axisCount,Nat.mul_add]
    exact Nat.le_trans (global v) (Nat.add_le_add_left (covered v) _)

theorem path_feasible (support : Supports E project rule J factor)
    (zero : ∀ v, J v t=0) (solution : Walk E s k t) (b : Nat) :
    Feasible project rule b J factor s t k := by
  have helper : ∀ {x y d}, Walk E x d y → ∀ {m}, Feasible project rule b J factor y t m →
      Feasible project rule b J factor x t (d+m) := by
    intro x y d p
    induction p with
    | root =>
      intro m H
      rw [Nat.zero_add]
      exact H
    | @snoc d u v _ e ih =>
      intro m H
      rw [show d+1+m=d+(m+1) by omega]
      exact ih (add_one support e H)
  have base : Feasible project rule b J factor t t 0 := by
    refine ⟨[],rfl,fun _ _ _ => ⟨[],.root,fun _ => Nat.le_refl _⟩,?_⟩
    intro v
    rw [zero]
    exact Nat.zero_le _
  exact helper solution base

theorem joint_le (covers : Covers project rule b s t w)
    (ok : AxisOK J factor s w) : joint project rule b J factor s t ≤ w.length :=
  minimum_le ⟨w,rfl,covers,ok⟩

theorem joint_admissible (support : Supports E project rule J factor)
    (zero : ∀ v, J v t=0) (b : Nat) :
    Admissible E (fun x => joint project rule b J factor x t) 1 t := by
  intro x d p
  rw [Nat.one_mul]
  exact minimum_le (path_feasible support zero p b)

theorem joint_consistent (support : Supports E project rule J factor)
    (zero : ∀ v, J v t=0) (b : Nat)
    {x y : X} (step : E x y) {d : Nat} (reach : Walk E y d t) :
    joint project rule b J factor x t ≤ joint project rule b J factor y t + 1 :=
  minimum_le (add_one support step (minimum_spec
    (P:=Feasible project rule b J factor y t) ⟨d,path_feasible support zero reach b⟩).1)

theorem weighted_joint (budget : Feasible project rule b J factor s t k)
    (groups : List (Group T)) (paid : Allocated groups b scale) :
    total (groups.map (projected project rule s t)) ≤
      scale*joint project rule b J factor s t := by
  have best : Feasible project rule b J factor s t (joint project rule b J factor s t) :=
    (minimum_spec (P:=Feasible project rule b J factor s t) ⟨k,budget⟩).1
  obtain ⟨v,len,paths,_⟩ := best
  rw [← len]
  exact weighted_le paths groups paid

theorem dominated_admissible (support : Supports E project rule J factor)
    (zero : ∀ v, J v t=0) {h : X → Nat}
    (le : ∀ x, h x ≤ scale*joint project rule b J factor x t) :
    Admissible E h scale t := by
  intro x d p
  exact Nat.le_trans (le x) (Nat.mul_le_mul_left scale
    (minimum_le (path_feasible support zero p b)))

theorem axis_append (v : Bool) (l r : List (Full T)) :
    axisCount v (l++r)=axisCount v l + axisCount v r := by
  induction l with
  | nil => simp [axisCount]
  | cons a l ih =>
    change (if a.2=v then 1 else 0)+axisCount v (l++r)=
      ((if a.2=v then 1 else 0)+axisCount v l)+axisCount v r
    rw [ih,Nat.add_assoc]

theorem axis_copies (v : Bool) (a : Full T) (k : Nat) :
    axisCount v (copies a k) = if a.2=v then k else 0 := by
  induction k with
  | zero => simp [axisCount,copies]
  | succ k ih =>
    simp only [copies,axisCount,ih]
    by_cases eq : a.2=v <;> simp [eq,Nat.add_comm]

theorem axis_cash (v : Bool) (V H : T → Nat) (all : List T) :
    axisCount v (cash V H all) = total (all.map (if v then V else H)) := by
  induction all with
  | nil => simp [cash,axisCount,total]
  | cons i xs ih =>
    cases v <;> simp [cash,axis_append,axis_copies,ih,total]

theorem common_cash (V H : T → Nat) (all : List T)
    (paths : Covers project rule b s t (cash V H all))
    (vertical : J true s ≤ factor*total (all.map V))
    (horizontal : J false s ≤ factor*total (all.map H)) :
    joint project rule b J factor s t ≤ total (all.map V) + total (all.map H) := by
  rw [← length_cash]
  apply joint_le paths
  intro v
  rw [axis_cash]
  cases v
  · exact horizontal
  · exact vertical

#print axioms minimum_exists
#print axioms wallet
#print axioms weighted_le
#print axioms dynamic_admissible
#print axioms joint_admissible
#print axioms joint_consistent
#print axioms weighted_joint
#print axioms dominated_admissible
#print axioms common_cash
end OptimalSearch
