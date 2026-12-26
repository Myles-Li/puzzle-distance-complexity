-- SPDX-License-Identifier: MIT
import StrictBudget

/-!
三行带的实际滑步。数字块按标签存位置，坐标和停车引理一致，从一开始。
高度一律计经中央行的距离，后续只在终点使用一次停车引理。
-/
open ClearRows OptimalSearch Parking
namespace Belt

structure Data (T : Type) where
  n : Nat
  k : Int
  goal : Box T
  tiles : List T
  nodup : Distinct tiles
  full : ∀ i, i ∈ tiles
  L : Int
  R : Int
  lr : L ≤ R

def Solid {T : Type} (n : Nat) (x : Box T) : Prop :=
  Proper n x.1 x.2 ∧ ∀ p, InBoard n p → p ≠ x.2 → ∃ i, x.1 i = p

variable {T : Type} {d : Data T} {x y z : Box T} {n : Nat}
    {a b e f g j : Nat} {s t : P}

def pot (d : Data T) (x : Box T) :=
  total (d.tiles.map (baseV d.k x d.goal)) + total (d.tiles.map (mdH x d.goal))

def level (d : Data T) (x : Box T) (i : T) :=
  baseV d.k x d.goal i + mdH x d.goal i

theorem pot_total (d : Data T) (x : Box T) : pot d x = total (d.tiles.map (level d x)) := by
  unfold pot
  generalize d.tiles = us
  induction us with
  | nil => rfl
  | cons i us ih =>
    simp only [List.map_cons,total]
    rw [show level d x i = baseV d.k x d.goal i + mdH x d.goal i from rfl]
    omega

-- 整个带区映为同一列。估计带外的移动，可保证最终水平跨度仍足够大。
def flatten (d : Data T) (u : Int) :=
  if u < d.L then u else if u ≤ d.R then d.L else u - (d.R-d.L)

def Shift (d : Data T) (x y : Box T) (e : Nat) :=
  ∀ i, (flatten d (x.1 i).2 - flatten d (y.1 i).2).natAbs ≤ e

structure Paid (d : Data T) (x y : Box T) (a b e : Nat) : Prop where
  path : ∃ l, l ≤ a ∧ Walk (RealEdge d.n) x l y ∧ l + pot d y ≤ pot d x + 2*b
  width : Shift d x y e
  solid : Solid d.n y

theorem stay (d : Data T) (ok : Solid d.n x) : Paid d x x 0 0 0 :=
  ⟨⟨0,by decide,.root,by omega⟩,fun i => by simp,ok⟩

theorem Paid.trans (p : Paid d x y a b e) (q : Paid d y z f g j) :
    Paid d x z (a+f) (b+g) (e+j) := by
  obtain ⟨s,hs,ps,cs⟩ := p.path
  obtain ⟨t,ht,pt,ct⟩ := q.path
  refine ⟨⟨s+t,Nat.add_le_add hs ht,ps.join pt,by omega⟩,?_,q.solid⟩
  intro i
  have := p.width i
  have := q.width i
  omega

theorem Paid.widen (p : Paid d x y a b e) (time : a ≤ f) (bad : b ≤ g)
    (shift : e ≤ j) : Paid d x y f g j := by
  obtain ⟨s,hs,ps,cs⟩ := p.path
  exact ⟨⟨s,by omega,ps,by omega⟩,fun i => Nat.le_trans (p.width i) shift,p.solid⟩

def next (x : Box T) (p : P) : Box T := (scatter x.1 x.2 p,p)

theorem Solid.take (ok : Solid n x) (good : InBoard n s) (adj : Adj x.2 s) :
    RealEdge n x (next x s) ∧ Solid n (next x s) := by
  have ne : s ≠ x.2 := by intro e; rw [e] at adj; unfold Adj at adj; omega
  have hit := ok.2 s good ne
  refine ⟨⟨ok.1,good,adj,rfl,hit⟩,preserve (.step good adj) ok.1,?_⟩
  intro p hp np
  change p ≠ s at np
  by_cases same : p = x.2
  · obtain ⟨i,hi⟩ := hit
    exact ⟨i,by simp [next,scatter,hi,same]⟩
  · obtain ⟨i,hi⟩ := ok.2 p hp same
    exact ⟨i,by simp [next,scatter,hi,np]⟩

theorem remainder (F G : T → Nat) (us : List T) (h : ∀ j, j ∈ us → F j = G j) :
    total (us.map F) = total (us.map G) := by
  induction us with
  | nil => rfl
  | cons j us ih =>
    rw [List.map_cons,List.map_cons,total,total,h j (by simp)]
    rw [ih (fun i m => h i (by simp [m]))]

theorem transfer (F G : T → Nat) (us : List T) (ok : Distinct us) (i : T) (m : i ∈ us)
    (rest : ∀ j, j ≠ i → F j = G j) :
    total (us.map F) + G i = total (us.map G) + F i := by
  induction us with
  | nil => simp at m
  | cons j us ih =>
    rw [List.map_cons,List.map_cons,total,total]
    by_cases eq : j = i
    · subst j
      rw [remainder F G us (fun t mt => rest t (fun e => ok.1 (e ▸ mt)))]
      omega
    · have h := ih ok.2 ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
      rw [rest j eq]
      omega

def Progress (d : Data T) (x : Box T) (s : P) :=
  ∀ i, x.1 i = s → s.1 = x.2.1 ∧
    ((s.2 < x.2.2 ∧ d.R ≤ (d.goal.1 i).2 ∧ x.2.2 ≤ d.R) ∨
     (x.2.2 < s.2 ∧ (d.goal.1 i).2 ≤ d.L ∧ d.L ≤ x.2.2))

theorem charge (ok : Solid d.n x) (good : InBoard d.n s) (adj : Adj x.2 s)
    (cost : 1 ≤ b ∨ Progress d x s) (shift : (flatten d x.2.2 - flatten d s.2).natAbs ≤ e) :
    Paid d x (next x s) 1 b e := by
  obtain ⟨step,solid⟩ := ok.take good adj
  obtain ⟨i,hit⟩ := step.2.2.2.2
  change x.1 i = s at hit
  refine ⟨⟨1,Nat.le_refl _,.snoc .root step,?_⟩,?_,solid⟩
  · rw [pot_total,pot_total]
    have back (j : T) (neq : j ≠ i) : level d (next x s) j = level d x j := by
      have nj : x.1 j ≠ s := fun he => neq (ok.1.unique _ _ (he.trans hit.symm))
      simp [level,baseV,mdH,budgetH,next,scatter,nj]

    have eq := transfer (level d (next x s)) (level d x) _ d.nodup i (d.full i) back
    have moved : 1 + level d (next x s) i ≤ level d x i + 2*b := by
      simp only [level,baseV,mdH,budgetH,next,scatter,hit,if_true]
      unfold Adj at adj
      rcases cost with c|c
      · omega
      · have q := c i hit
        omega
    omega
  · intro j
    by_cases h : x.1 j = s
    · simp only [next,scatter,h,if_true]
      omega
    · simp [next,scatter,h]

theorem vertical_step (ok : Solid d.n x) (good : InBoard d.n s) (adj : Adj x.2 s)
    (eq : x.2.2 = s.2) : Paid d x (next x s) 1 1 0 :=
  charge ok good adj (.inl (by decide)) (by simp [eq])

theorem flatten_lip (d : Data T) (u v : Int) :
    (flatten d u - flatten d v).natAbs ≤ (u-v).natAbs ∧
    (u-v).natAbs ≤ (flatten d u - flatten d v).natAbs + (d.R-d.L).natAbs := by
  have := d.lr
  unfold flatten
  split <;> split <;> repeat first | omega | split

theorem flatten_eq (d : Data T) {u : Int} (hu : d.L ≤ u ∧ u ≤ d.R) :
    flatten d u = d.L := by
  simp [flatten,Int.not_lt.mpr hu.1,hu.2]

end Belt

