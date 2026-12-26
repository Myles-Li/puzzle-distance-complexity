-- SPDX-License-Identifier: MIT
-- 固定加性阈值的边框填充。物理坐标为 (行,列)，从一起算。
-- 将旧盘下移 t 行，右边和上方的补充格以及旧角全部放置归位数字。
import GeoMetric
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)

namespace MDPad
set_option maxHeartbeats 800000
variable {n t k : Nat} {z q : Pos} {X : Normal n}

def up (t : Nat) (z : Pos) : Pos := (z.1+t,z.2)
def down (t : Nat) (z : Pos) : Pos := (z.1-t,z.2)
def corner (n : Nat) : Pos := (n,n)
def Slot (n : Nat) (z : Pos) := InBoard n z ∧ z≠corner n
instance (n : Nat) (z : Pos) : Decidable (Slot n z) := by
  unfold Slot InBoard; infer_instance

theorem up_down (t : Nat) (z : Pos) : up t (down t z)=z := by simp [up,down]
theorem down_up (t : Nat) (z : Pos) : down t (up t z)=z := by simp [up,down]
theorem up_inj {a b : Pos} (p : up t a=up t b) : a=b := by
  have h := congrArg (down t) p
  simpa only [down_up] using h

theorem up_inside (t : Nat) (h : InBoard n z) : InBoard (n+t:Nat) (up t z) := by
  simp only [up,InBoard] at *
  omega

theorem up_slot (t : Nat) (h : Slot n z) : Slot (n+t) (up t z) := by
  refine ⟨up_inside _ h.1,?_⟩
  intro e
  have a := h.1
  apply h.2
  simp only [up,corner,Prod.mk.injEq,InBoard] at a e
  apply Prod.ext <;> simp only [corner] <;> omega

def index (h : Slot n z) : Number n := ⟨offset n z,valid_offset h.1 h.2⟩

theorem index_ok (h : Slot n z) : cell n (index h)=z := by
  have a := h.1
  unfold InBoard at a
  have hn : 0<n := by omega
  have rv : ((z.1-1).toNat:Int)=z.1-1 := Int.toNat_of_nonneg (by omega)
  have cv : ((z.2-1).toNat:Int)=z.2-1 := Int.toNat_of_nonneg (by omega)
  have low : (z.2-1).toNat<n := by omega
  simp only [cell,index,offset,Nat.mul_add_div hn,Nat.mul_add_mod,
    Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
  apply Prod.ext <;> dsimp only <;> omega

def lift (t : Nat) (i : Number n) : Number (n+t) := index (up_slot t (cell_inside n i))

theorem cell_lift (t : Nat) (i : Number n) : cell (n+t) (lift t i)=up t (cell n i) :=
  index_ok _

theorem lift_inj (i j : Number n) (h : lift t i=lift t j) : i=j := by
  have eq := congrArg (cell (n+t)) h
  rw [cell_lift,cell_lift] at eq
  exact cell_inj n _ _ (up_inj eq)

def Regular (n t : Nat) (j : Number (n+t)) := Slot n (down t (cell (n+t) j))
instance (n t : Nat) (j : Number (n+t)) : Decidable (Regular n t j) := by
  unfold Regular; infer_instance

theorem regular_lift (t : Nat) (i : Number n) : Regular n t (lift t i) := by
  unfold Regular
  rw [cell_lift,down_up]
  exact cell_inside _ i

theorem old_of_regular {j : Number (n+t)} (h : Regular n t j) : lift t (index h)=j := by
  apply cell_inj (n+t)
  rw [cell_lift,index_ok,up_down]

def pad (t : Nat) (X : Normal n) : Normal (n+t) :=
  (fun j => if h : Regular n t j then up t (X.1 (index h)) else cell (n+t) j,
   corner (n+t))

theorem pad_old (t : Nat) (X : Normal n) (i : Number n) :
    (pad t X).1 (lift t i)=up t (X.1 i) := by
  have h := regular_lift t i
  have e : index h=i := lift_inj _ _ (old_of_regular h)
  simp only [pad,dif_pos h,e]

theorem pad_new {j : Number (n+t)} (h : ¬Regular n t j) :
    (pad t X).1 j=cell (n+t) j := dif_neg h

theorem pad_goal (t n : Nat) : pad t (rowGoal n)=rowGoal (n+t) := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : Regular n t j
  · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular h⟩
    rw [pad_old]
    exact (cell_lift t i).symm
  exact pad_new h

theorem slot_orig (ok : Filled n X) (b : X.2=corner n) (i : Number n) : Slot n (X.1 i) :=
  ⟨ok.1.labeled i,fun h => ok.1.apart i (h.trans b.symm)⟩

theorem pad_short (t : Nat) (X : Normal n) (d : Nat)
    (h : ∀ i, Geo.weight (rowGoal n) X i≤d) (j : Number (n+t)) :
    Geo.weight (rowGoal (n+t)) (pad t X) j≤d := by
  by_cases a : Regular n t j
  · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular a⟩
    have r := h i
    simp only [Geo.weight,Geo.md,rowGoal,pad_old,cell_lift,up] at r ⊢
    omega
  simp [Geo.weight,Geo.md,rowGoal,pad_new a]

theorem pad_full (t : Nat) (ok : Filled n X) (b : X.2=corner n) :
    Filled (n+t) (pad t X) := by
  have big : 0<n+t := by
    have h := ok.1.blank
    unfold InBoard at h; omega
  have g := goal_full big
  have inside (j : Number (n+t)) : Slot (n+t) ((pad t X).1 j) := by
    by_cases h : Regular n t j
    · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular h⟩
      rw [pad_old]
      exact up_slot _ (slot_orig ok b _)
    rw [pad_new h]
    exact cell_inside _ _
  have sep (i : Number n) (j : Number (n+t)) (h : ¬Regular n t j) :
      (pad t X).1 (lift t i)≠(pad t X).1 j := by
    rw [pad_old,pad_new h]
    intro e
    apply h
    unfold Regular
    rw [←e,down_up]
    exact slot_orig ok b _
  refine ⟨⟨g.1.blank,fun j => (inside j).1,fun j => (inside j).2,?_⟩,?_⟩
  · intro i j e
    by_cases h : Regular n t i
    · obtain ⟨p,rfl⟩ : ∃ p, lift t p=i := ⟨_,old_of_regular h⟩
      by_cases f : Regular n t j
      · obtain ⟨q,rfl⟩ : ∃ q, lift t q=j := ⟨_,old_of_regular f⟩
        rw [pad_old,pad_old] at e
        exact congrArg (lift t) (ok.1.unique _ _ (up_inj e))
      exact (sep _ _ f e).elim
    by_cases f : Regular n t j
    · obtain ⟨q,rfl⟩ : ∃ q, lift t q=j := ⟨_,old_of_regular f⟩
      exact (sep _ _ h e.symm).elim
    rw [pad_new h,pad_new f] at e
    exact cell_inj _ _ _ e
  intro z a h
  obtain ⟨j,eq⟩ := g.2 z a h
  change cell (n+t) j=z at eq
  by_cases f : Regular n t j
  · rw [←eq]
    obtain ⟨i,atI⟩ := ok.2 _ f.1 (fun e => f.2 (e.trans b))
    exact ⟨lift t i,by rw [pad_old,atI,up_down]⟩
  exact ⟨j,(pad_new f).trans eq⟩

theorem map_eq {A B : Type} {f g : A → B} {xs : List A}
    (same : ∀ i, i∈xs → f i=g i) : xs.map f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons,same a (by simp),ih (fun i h => same i (by simp [h]))]

-- 仅对非零项换指标，补进来的所有归位牌对曼哈顿和都没有贡献。
theorem change_labels {A B : Type} [DecidableEq B] (xs : List A) (ys : List B)
    (f : A → B) (inj : ∀ i j, f i=f j → i=j) (clean : Distinct xs)
    (uniq : Distinct ys) (full : ∀ j, j∈ys) (g : B → Nat)
    (support : ∀ j, g j≠0 → ∃ i, i∈xs ∧ f i=j) :
    total (xs.map (fun i => g (f i)))=total (ys.map g) := by
  induction xs generalizing g with
  | nil =>
    have hz : g=fun _ => 0 := by
      funext j
      by_cases good : g j=0
      · exact good
      obtain ⟨_,m,_⟩ := support j good
      contradiction
    rw [hz,total_zero,total_zero]
  | cons i xs ih =>
    let u (j : B) := if j=f i then 0 else g j
    have ok := Belt.transfer g u ys uniq (f i) (full _) (by intro j ne; simp [u,ne])
    have tail := ih clean.2 u (by
      intro j h
      have ne : j≠f i := by intro eq; apply h; simp [u,eq]
      obtain ⟨k,m,e⟩ := support j (by simpa [u,ne] using h)
      rcases List.mem_cons.mp m with rfl|r
      · exact (ne e.symm).elim
      exact ⟨k,r,e⟩)
    have eq : xs.map (fun j => u (f j))=xs.map (fun j => g (f j)) := by
      apply map_eq
      intro j m
      have ne : f j ≠ f i := fun e => clean.1 ((inj j i e) ▸ m)
      simp [u,ne]
    have z : u (f i)=0 := by simp [u]
    rw [eq] at tail
    rw [List.map_cons,total]
    omega

theorem score (t : Nat) (X : Normal n) :
    Geo.score (n+t) (pad t X)=Geo.score n X := by
  have h := change_labels (Geo.labels n) (Geo.labels (n+t)) (lift t)
    lift_inj (Geo.clean_labels _) (Geo.clean_labels _) (Geo.complete_labels _)
    (Geo.weight (rowGoal (n+t)) (pad t X)) (by
      intro j nz
      by_cases a : Regular n t j
      · exact ⟨_,Geo.complete_labels _ _,old_of_regular a⟩
      exfalso; apply nz; simp [Geo.weight,Geo.md,rowGoal,pad_new a])
  have e : (fun i => Geo.weight (rowGoal (n+t)) (pad t X) (lift t i))=
      Geo.weight (rowGoal n) X := by
    funext i
    simp only [Geo.weight,rowGoal,Geo.md,pad_old,cell_lift,up]
    omega
  rw [e] at h
  exact h.symm

#print axioms pad_full
#print axioms pad_short
#print axioms score
end MDPad
