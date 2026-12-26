-- SPDX-License-Identifier: MIT
-- 每根管用一个布尔位表示是否还未接入。候选搜索不再逐个比较剩余管号。
import RibbonCache
namespace DirectedTRVB.Mask
open Cache Marked Junction CutTree Cubic
abbrev Flags := Array Bool
abbrev Ready (a : Flags) (j : Nat) := a.get? j = some true

def clear (a : Flags) (j : Nat) : Flags :=
  if h : j < a.size then a.set ⟨j,h⟩ false else a

theorem clear_ok (a : Flags) (j k : Nat) :
    Ready (clear a j) k ↔ Ready a k ∧ k ≠ j := by
  unfold Ready clear
  by_cases h : j < a.size
  · rw [dif_pos h]
    by_cases r : k < a.size
    · have s : k < (a.set ⟨j,h⟩ false).size := by rw [Array.size_set]; exact r
      rw [Array.get?,dif_pos s,Array.get?,dif_pos r,Array.getElem_set]
      by_cases eq : j=k
      · subst j; simp
      · simp [eq,Ne.symm eq]
    · have s : ¬ k < (a.set ⟨j,h⟩ false).size := by rw [Array.size_set]; exact r
      rw [Array.get?,dif_neg s,Array.get?,dif_neg r]
      simp
  rw [dif_neg h]
  by_cases eq : k=j
  · subst k
    rw [Array.get?,dif_neg h]
    simp
  simp [eq]

def erase (a : Flags) : Tubes → Flags
  | [] => a
  | v::vs => erase (clear a v) vs

def Matches (a : Flags) (u : Tubes) := ∀ j, Ready a j ↔ j ∈ u

variable {a : Flags} {u : Tubes}

theorem erased (du : distinct u) (h : Matches a u) (l : Tubes) :
    Matches (erase a l) (unvisited u l) := by
  induction l generalizing a u with
  | nil => exact h
  | cons v vs ih =>
    obtain ⟨clean,spec,_⟩ := drop_spec (x:=v) du
    apply ih clean
    intro j
    rw [clear_ok,h j,spec]

def blank (n : Nat) (i : Bool) : Flags :=
  (false :: i :: (!i) :: List.replicate n true).toArray

theorem replica (n j : Nat) : (List.replicate n true).get? j = some true ↔ j<n := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate]
    | succ j => simp [List.replicate,ih]; omega

theorem serial_iff (n s j : Nat) : j ∈ serial s n ↔ s≤j ∧ j<s+n := by
  induction n generalizing s with
  | zero => simp [serial]
  | succ n ih =>
    rw [serial,List.mem_cons,ih]
    omega

theorem blank_ok (n : Nat) (i : Bool) :
    Matches (blank n i) (Q (!i) :: serial 3 n) := by
  intro j
  rw [Ready,blank,array_get,Array.data_toArray,List.mem_cons,serial_iff]
  match j with
  | 0 | 1 | 2 => cases i <;> simp [Q]
  | j+3 =>
    rw [List.get?_cons_succ,List.get?_cons_succ,List.get?_cons_succ,replica]
    unfold Q
    split <;> omega
def old (a : Flags) : Tubes → Bool
  | [] => false
  | i::l => if Ready a i then old a l else true

theorem old_eq (h : Matches a u) (l : Tubes) : old a l = hasOld u l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [old,hasOld,h i,ih]

def first (g : Net) (a : Flags) : Tubes → Option (Nat × Tubes)
  | [] => none
  | v::vs =>
    if old a (g.legs v) then some (v,vs)
    else match first g a vs with
      | none => none
      | some (w,r) => some (w,v::r)

theorem first_eq (h : Matches a u) (g : Net) (l : Tubes) :
    first g a l = pull g u l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [first,pull,old_eq h,ih]
    cases pull g u vs <;> rfl

def order (g : Net) : Nat → Flags → Tubes → Tubes
  | 0,_,_ => []
  | n+1,a,vs =>
    match first g a vs with
    | none => []
    | some (v,r) => v :: order g n (erase a (g.legs v)) r

theorem order_eq (du : distinct u) (h : Matches a u) (g : Net) (n : Nat) (l : Tubes) :
    order g n a l = arrange g n u l := by
  induction n generalizing a u l with
  | zero => rfl
  | succ n ih =>
    rw [order,arrange,first_eq h]
    cases pull g u l with
    | none => rfl
    | some z =>
      obtain ⟨v,r⟩ := z
      exact congrArg (List.cons v) (ih (removal du).1 (erased du h (g.legs v)) r)

variable {W : Type} [DecidableEq W]

def solve (e : Enum W) (pool : Array Tubes) (i : Bool) (k : Edge W → Bool) :=
  let l := seeds e k
  order ⟨read pool,fun _ => 0⟩ l.length (blank (3*count e - 1) i) l

theorem solve_eq (e : Enum W) (pool : Array Tubes) (i : Bool) (k : Edge W → Bool) :
    solve e pool i k = Cache.solve e pool i k := by
  have clean := remaining_clean e i
  rw [remaining,rest_serial] at clean
  exact order_eq clean (blank_ok _ _) _ _ _

/-- 记录逐项探测的管位数，碰到旧管即停止。被选中的交口再执行清位。 -/
def tests (a : Flags) : Tubes → Nat
  | [] => 0
  | x::xs => if Ready a x then tests a xs+1 else 1

def scan (g : Net) (a : Flags) : Tubes → Nat
  | [] => 0
  | v::vs => tests a (g.legs v) + if old a (g.legs v) then 0 else scan g a vs

def accesses (g : Net) : Nat → Flags → Tubes → Nat
  | 0,_,_ => 0
  | n+1,a,vs =>
    scan g a vs + match first g a vs with
    | none => 0
    | some (v,r) => (g.legs v).length + accesses g n (erase a (g.legs v)) r

theorem tests_le (a : Flags) (xs : Tubes) : tests a xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [tests,List.length_cons]
    split <;> omega

theorem scan_le (h : Matches a u) {g : Net} (w : ∀ j, (g.legs j).length ≤ 4)
    (l : Tubes) : scan g a l ≤ 4*tested g u l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih =>
    have bound := Nat.le_trans (tests_le a _) (w v)
    rw [scan,tested,old_eq h]
    split <;> omega

theorem accesses_le (du : distinct u) (h : Matches a u) {g : Net}
    (w : ∀ j, (g.legs j).length ≤ 4) (n : Nat) (l : Tubes) :
    accesses g n a l ≤ 4*visits g n u l := by
  induction n generalizing a u l with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have t := scan_le h w l
    rw [accesses,visits,first_eq h]
    cases pull g u l with
    | none => exact t
    | some z =>
      obtain ⟨v,r⟩ := z
      have hv := w v
      have hb := ih (removal du).1 (erased du h (g.legs v)) r
      change scan g a l + ((g.legs v).length + accesses g n (erase a (g.legs v)) r)
        ≤ 4*(tested g u l + (visits g n (unvisited u (g.legs v)) r + 1))
      omega

theorem masks_bound (e : Enum W) (d : Digraph W) (b i : Bool) (k : Edge W → Bool) :
    let l := seeds e k
    let g := table e d b (fun _ => 0)
    let a := blank (3*count e - 1) i
    accesses g l.length a l ≤ 2*(count e*(count e+3)) := by
  have clean := remaining_clean e i
  rw [remaining,rest_serial] at clean
  have width (j : Nat) : ((table e d b (fun _ => 0)).legs j).length ≤ 4 := by
    rw [identical,net,encode]
    dsimp only
    cases atPos (hubs e) j with
    | none => exact Nat.zero_le _
    | some a =>
      dsimp only
      rw [List.length_map,four]
      exact Nat.le_refl _
  have t := accesses_le clean (blank_ok _ _) width (seeds e k).length (seeds e k)
  have r := Cache.reads e d b i k
  dsimp only at r ⊢
  omega

end DirectedTRVB.Mask

namespace AIG.Frame.Blueprint
open DirectedTRVB Bosboom Junction
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    (b : Blueprint d is gs z)

def maskedWitness : (I → Bool) → List Nat :=
  letI := b.q.eq
  let pool := b.cache
  fun x => Mask.solve b.names pool (x z) (labelFast b.q.plan x)

theorem maskedWitness_eq : b.maskedWitness = b.witness := by
  rw [← b.cachedWitness_eq]
  letI := b.q.eq
  funext x
  exact Mask.solve_eq b.names b.cache (x z) (labelFast b.q.plan x)

theorem masked_forward (l : Layers d) {x : I → Bool} (h : eval l x = true) :
    let a := b.panel
    let ws := b.maskedWitness x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  rw [maskedWitness_eq]
  exact b.forward l h

end AIG.Frame.Blueprint
#print axioms DirectedTRVB.Mask.order_eq
#print axioms DirectedTRVB.Mask.masks_bound
#print axioms AIG.Frame.Blueprint.masked_forward
