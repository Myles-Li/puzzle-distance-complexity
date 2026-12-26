/-
SPDX-License-Identifier: MIT
一般初盘的编号、逐格映射和三行带所需的端点事实。
编号采用初始坐标。因此数字的目标坐标函数同时是惯常行序标签的重命名。
-/
import Inversion
import StrictBudget
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1200000

abbrev Tile (n : Nat) := {z : Pos // InBoard n z ∧ z ≠ (1,1)}

def sigma (n : Nat) (i : Int) : Int :=
  let q := (n:Int)/8
  if i=1 ∨ i=n then (n:Int)+1-i
  else if i≤2*q then i+6*q-1
  else if i≤6*q then (n:Int)+1-i
  else i-6*q+1

def tau (n : Nat) (i : Int) : Int :=
  let q := (n:Int)/8
  if i≤2*q ∨ 6*q<i then (n:Int)+1-i
  else if i≤3*q then 7*q+1-i
  else if i≤4*q then 9*q+1-i
  else if i≤5*q then 7*q+1-i
  else 9*q+1-i

def rho (n : Nat) (i : Int) : Int :=
  let q := (n:Int)/8
  if i≤6*q then i+2*q else i-6*q

def special (p : Nat) (r : Int) : Bool :=
  decide (4 ≤ r ∧ r ≤ 3*(p:Int)+1 ∧ (r-4)%3=0)

def send (n p : Nat) (z : Pos) : Pos :=
  (sigma n z.1, if special p z.1 then rho n z.2 else tau n z.2)

def start (n : Nat) : Box (Tile n) := (fun i => i.val,(1,1))
def goal (n p : Nat) : Box (Tile n) := (fun i => send n p i.val,(n,n))

-- 先构造矩形坐标，再逐格去除唯一的空格。
def seq (j : Int) : Nat → List Int
  | 0 => []
  | w+1 => j :: seq (j+1) w

def grid (r : Int) (j : Int) (w : Nat) : Nat → List Pos
  | 0 => []
  | h+1 => (seq j w).map (fun c => (r,c)) ++ grid (r+1) j w h

instance inBoardDec (n : Int) (z : Pos) : Decidable (InBoard n z) := by
  unfold InBoard; infer_instance

def toTiles (n : Nat) : List Pos → List (Tile n)
  | [] => []
  | z::zs => if h : InBoard n z ∧ z ≠ (1,1) then ⟨z,h⟩::toTiles n zs else toTiles n zs

def labels (n : Nat) := toTiles n (grid 1 1 n n)

structure Size (n p : Nat) : Prop where
  large : 65536 ≤ n
  div : 8 ∣ n
  bands : 4096*p ≤ n

variable {n p : Nat}

theorem Size.mult (h : Size n p) : 8*((n:Int)/8)=n := by
  have := h.div
  omega

theorem sigma_spec (h : Size n p) {i : Int} (hi : 1≤i ∧ i≤n) :
    (1≤sigma n i ∧ sigma n i≤n) ∧ sigma n (sigma n i)=i ∧
    ((i≤(n:Int)/2 ∧ (n:Int)/2<sigma n i) ∨
     (sigma n i≤(n:Int)/2 ∧ (n:Int)/2<i)) := by
  have := h.mult
  have := h.large
  unfold sigma
  dsimp only
  split <;> try split
  all_goals repeat' first | omega | split

theorem tau_spec (h : Size n p) {i : Int} (hi : 1≤i ∧ i≤n) :
    (1≤tau n i ∧ tau n i≤n) ∧ tau n (tau n i)=i ∧
    ((i≤(n:Int)/2 ∧ (n:Int)/2<tau n i) ∨
     (tau n i≤(n:Int)/2 ∧ (n:Int)/2<i)) ∧
    (n:Int)/8 + 1 ≤ ((i-tau n i).natAbs:Int) := by
  have := h.mult
  have := h.large
  unfold tau
  dsimp only
  all_goals repeat' first | omega | split

theorem rho_spec (h : Size n p) {i : Int} (hi : 1≤i ∧ i≤n) :
    (1≤rho n i ∧ rho n i≤n) ∧
    (n:Int)/8 + 1 ≤ ((i-rho n i).natAbs:Int) := by
  have := h.mult
  have := h.large
  unfold rho
  dsimp only
  split <;> omega

theorem send_valid (h : Size n p) {z : Pos} (hz : InBoard n z) :
    InBoard n (send n p z) := by
  obtain ⟨a,b,c,d⟩ := hz
  have hr := (sigma_spec h ⟨a,b⟩).1
  refine ⟨hr.1,hr.2,?_⟩
  simp only [send]
  split
  · exact (rho_spec h ⟨c,d⟩).1
  · exact (tau_spec h ⟨c,d⟩).1

theorem send_inj (h : Size n p) {u v : Pos} (hu : InBoard n u) (hv : InBoard n v)
    (e : send n p u = send n p v) : u=v := by
  have er := congrArg (sigma n) (Prod.mk.inj e).1
  rw [(sigma_spec h ⟨hu.1,hu.2.1⟩).2.1,(sigma_spec h ⟨hv.1,hv.2.1⟩).2.1] at er
  apply Prod.ext er
  have ec := (Prod.mk.inj e).2
  rw [er] at ec
  split at ec
  · have := h.mult
    have := h.large
    have cu := hu.2.2
    have cv := hv.2.2
    unfold rho at ec
    dsimp only at ec
    split at ec <;> split at ec <;> omega
  · have eq := congrArg (tau n) ec
    rw [(tau_spec h hu.2.2).2.1,(tau_spec h hv.2.2).2.1] at eq
    exact eq

theorem corner (h : Size n p) : send n p (1,1)=((n:Int),(n:Int)) := by
  have := h.large
  have sp : special p 1=false := by simp [special]
  simp only [send,sp,Bool.false_eq_true,↓reduceIte,sigma,tau]
  apply Prod.ext
  · simp
  · dsimp only
    rw [if_pos (Or.inl (by omega))]
    omega

theorem start_ok (hn : 1≤n) : Proper n (start n).1 (start n).2 :=
  ⟨by simp [start,InBoard]; omega,fun i => i.property.1,
   fun i => i.property.2,fun _ _ e => Subtype.eq e⟩

theorem goal_ok (h : Size n p) : Proper n (goal n p).1 (goal n p).2 := by
  have hn := h.large
  have hs := start_ok (n:=n) (by omega)
  refine ⟨by simp [goal,InBoard]; omega,fun i => send_valid h i.property.1,?_,?_⟩
  · intro i hit
    exact i.property.2 (send_inj h i.property.1 hs.blank (hit.trans (corner h).symm))
  · intro i j e
    exact Subtype.eq (send_inj h i.property.1 j.property.1 e)

theorem horizontal (h : Size n p) (i : Tile n) :
    (n:Int)/8 + 1 ≤ (budgetH (start n) (goal n p) i:Int) := by
  have hi := i.property.1.2.2
  simp only [budgetH,start,goal,send]
  split
  · exact (rho_spec h hi).2
  · exact (tau_spec h hi).2.2.2

theorem cross (h : Size n p) (i : Tile n) :
    (((start n).1 i).1 ≤ (n:Int)/2 ∧ (n:Int)/2 < ((goal n p).1 i).1) ∨
    (((goal n p).1 i).1 ≤ (n:Int)/2 ∧ (n:Int)/2 < ((start n).1 i).1) :=
  (sigma_spec h ⟨i.property.1.1,i.property.1.2.1⟩).2.2

theorem upper_lane (h : Size n p) (i : Tile n) {j : Nat} (_hj : j<p)
    (row : i.val.1=3+3*(j:Int) ∨ i.val.1=2+3*(j:Int))
    (col : 5*(n:Int)/8+1≤i.val.2 ∧ i.val.2≤11*(n:Int)/16+1) :
    ((goal n p).1 i).2 ≤ 5*(n:Int)/8+1 := by
  have := h.mult
  have := h.large
  have sp : special p i.val.1=false := by
    simp only [special,decide_eq_false_iff_not]; omega
  simp only [goal,send,sp,Bool.false_eq_true,↓reduceIte,tau]
  split <;> try omega
  all_goals repeat' first | omega | split

theorem lower_lane (h : Size n p) (i : Tile n) {j : Nat} (hj : j<p)
    (row : i.val.1=4+3*(j:Int))
    (col : 5*(n:Int)/8+1≤i.val.2 ∧ i.val.2≤11*(n:Int)/16+1) :
    11*(n:Int)/16+1 ≤ ((goal n p).1 i).2 := by
  have := h.mult
  have := h.large
  have sp : special p i.val.1=true := by
    simp only [special,decide_eq_true_eq]; omega
  simp only [goal,send,sp,↓reduceIte,rho]
  split <;> omega


variable {A B : Type}

theorem mem_plus {x : A} {l m : List A} : x ∈ l ++ m ↔ x ∈ l ∨ x ∈ m := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem distinct_plus {l m : List A} (d : Distinct l) (e : Distinct m)
    (apart : ∀ i, i∈l → i∉m) : Distinct (l++m) := by
  induction l with
  | nil => exact e
  | cons i l ih =>
    exact ⟨fun h => (mem_plus.mp h).elim d.1 (apart _ (by simp)),
      ih d.2 (fun _ h => apart _ (by simp [h]))⟩

theorem distinct_image {l : List A} (d : Distinct l) (f : A → B)
    (inj : ∀ i j, f i=f j → i=j) : Distinct (l.map f) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine ⟨?_,ih d.2⟩
    intro e
    obtain ⟨j,hj,h⟩ := List.mem_map.mp e
    exact d.1 (inj _ _ h ▸ hj)

theorem seq_size (j : Int) (w : Nat) : (seq j w).length=w := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih => simp [seq,ih]

theorem seq_mem {i j : Int} {w : Nat} : i∈seq j w ↔ j≤i ∧ i<j+(w:Int) := by
  induction w generalizing j with
  | zero => simp [seq]; omega
  | succ w ih => simp only [seq,List.mem_cons,ih]; omega

theorem seq_distinct (j : Int) (w : Nat) : Distinct (seq j w) := by
  induction w generalizing j with
  | zero => trivial
  | succ w ih => exact ⟨fun h => by have := seq_mem.mp h; omega,ih _⟩

theorem grid_size (r j : Int) (w h : Nat) : (grid r j w h).length=h*w := by
  induction h generalizing r with
  | zero => simp [grid]
  | succ h ih =>
    rw [grid,List.length_append,List.length_map,seq_size,ih,Nat.succ_mul,Nat.add_comm]

theorem grid_mem {z : Pos} {r j : Int} {w h : Nat} :
    z∈grid r j w h ↔ r≤z.1 ∧ z.1<r+(h:Int) ∧ j≤z.2 ∧ z.2<j+(w:Int) := by
  cases z with
  | mk a b =>
    induction h generalizing r with
    | zero => simp [grid]; omega
    | succ h ih =>
      simp only [grid,mem_plus,List.mem_map,seq_mem,Prod.mk.injEq,ih]
      constructor
      · rintro (⟨i,hi,e,f⟩|ss) <;> omega
      · intro good
        by_cases e : r=a
        · exact Or.inl ⟨b,by omega,e,rfl⟩
        · exact Or.inr (by omega)

theorem grid_distinct (r j : Int) (w h : Nat) : Distinct (grid r j w h) := by
  induction h generalizing r with
  | zero => trivial
  | succ h ih =>
    apply distinct_plus (distinct_image (seq_distinct j w) _ (by
      intro i j e; exact (Prod.mk.inj e).2)) (ih _)
    intro i hi hm
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    have := (grid_mem.mp hm).1
    simp at this; omega

theorem toTiles_mem {i : Tile n} {l : List Pos} : i∈toTiles n l ↔ i.val∈l := by
  induction l with
  | nil => simp [toTiles]
  | cons z l ih =>
    rw [toTiles,List.mem_cons]
    split
    next good =>
      rw [List.mem_cons,ih]
      exact or_congr ⟨fun e => congrArg Subtype.val e,fun e => Subtype.eq e⟩ Iff.rfl
    next bad =>
      have ne : i.val≠z := fun e => bad (e ▸ i.property)
      simp [ne,ih]

theorem toTiles_distinct (n : Nat) {l : List Pos} (d : Distinct l) :
    Distinct (toTiles n l) := by
  induction l with
  | nil => trivial
  | cons z l ih =>
    rw [toTiles]
    split
    · exact ⟨fun h => d.1 (toTiles_mem.mp h),ih d.2⟩
    · exact ih d.2

theorem toTiles_size {l : List Pos} (d : Distinct l)
    (all : ∀ z, z∈l → InBoard n z) :
    (toTiles n l).length + (if (1,1)∈l then 1 else 0) = l.length := by
  induction l with
  | nil => simp [toTiles]
  | cons z l ih =>
    have eq := ih d.2 (fun a ha => all a (by simp [ha]))
    have ok := all z (by simp)
    by_cases e : z=(1,1)
    · subst z
      have := d.1
      rw [if_neg this] at eq
      simp [toTiles] at eq ⊢
      exact eq
    · simp [toTiles,ok,e,Ne.symm e]
      by_cases he : (1,1)∈l <;> simp [he] at eq ⊢ <;> omega

theorem labels_mem (i : Tile n) : i∈labels n := by
  have := i.property.1
  unfold InBoard at this
  rw [labels,toTiles_mem,grid_mem]
  omega

theorem labels_distinct (n : Nat) : Distinct (labels n) :=
  toTiles_distinct n (grid_distinct 1 1 n n)

theorem labels_size (hn : 1≤n) : (labels n).length+1=n*n := by
  have inside (z) (hz : z∈grid 1 1 n n) : InBoard n z := by
    have := grid_mem.mp hz
    unfold InBoard; omega
  have e := toTiles_size (grid_distinct 1 1 n n) inside
  have corner : (1,1)∈grid 1 1 n n := by rw [grid_mem]; simp; omega
  rw [if_pos corner,grid_size] at e
  exact e

#print axioms goal_ok
#print axioms horizontal
#print axioms lower_lane
#print axioms upper_lane
#print axioms labels_size
#print axioms labels_distinct
#print axioms labels_mem
end OptimalSearch.Sliding.Hard

