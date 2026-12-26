-- 只为在某子句中实际出现的变量建立端口。重复同一变量时可合并该槽位。
import LoopClause
namespace LoopLock.Sparse
open LoopLock Network SAT

def nums : Nat → List Nat
  | 0 => []
  | n+1 => n::nums n

theorem nums_len (n : Nat) : (nums n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nums,ih]

theorem nums_mem {n i : Nat} : i ∈ nums n ↔ i<n := by
  induction n with
  | zero => simp [nums]
  | succ n ih => rw [nums,List.mem_cons,ih]; omega

theorem nums_uniq (n : Nat) : uniq (nums n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨fun h => Nat.lt_irrefl _ (nums_mem.mp h),ih⟩

theorem uniq_filter {α : Type} {xs : List α} (d : uniq xs) (f : α → Bool) :
    uniq (xs.filter f) := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun h => d.1 (List.mem_filter.mp h).1,ih d.2⟩
    · exact ih d.2

theorem uniq_size {α : Type} [DecidableEq α] {xs ys : List α} (d : uniq xs)
    (sub : ∀ i, i ∈ xs → i ∈ ys) : xs.length ≤ ys.length := by
  have a := code_diff d sub
  have b : ∀ k, k ∈ xs.map (code ys) → k ∈ ys.map (code ys) := by
    intro k h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨_,sub _ m,e⟩
  have t := subset_size a b
  simpa using t

def touches (f : Formula) (i j : Nat) : Bool := f.has i j true || f.has i j false
def sites (f : Formula) (i : Nat) := (nums f.clauses).filter (touches f i)
def span (f : Formula) (i : Nat) := (sites f i).length
def site (f : Formula) (i k : Nat) : Nat := ((sites f i).get? k).getD 0

theorem sites_unique (f : Formula) (i : Nat) : uniq (sites f i) :=
  uniq_filter (nums_uniq _) _

theorem sites_mem {f : Formula} {i j : Nat} :
    j ∈ sites f i ↔ j<f.clauses ∧ touches f i j=true := by
  rw [sites,List.mem_filter,nums_mem]

theorem has_site {f : Formula} {i j : Nat} {d : Bool} (hj : j<f.clauses)
    (h : f.has i j d=true) : j ∈ sites f i := by
  apply sites_mem.mpr
  refine ⟨hj,?_⟩
  cases d <;> simp [touches,h]

theorem site_index {f : Formula} {i j : Nat} (h : j ∈ sites f i) :
    site f i (index j (sites f i))=j := by
  simp [site,at_index h]

theorem at_site {f : Formula} {i k : Nat} (e : k<span f i) :
    site f i k ∈ sites f i ∧ index (site f i k) (sites f i)=k := by
  obtain ⟨j,t⟩ := some_at (xs:=sites f i) e
  have z : site f i k=j := by simp [site,t]
  rw [z]
  exact index_at (sites_unique f i) t

theorem site_eq {f : Formula} {i j k : Nat} (e : k<span f i) :
    j=site f i k ↔ j ∈ sites f i ∧ index j (sites f i)=k := by
  constructor
  · intro h; subst j; exact at_site e
  · rintro ⟨h,t⟩; rw [←t,site_index h]

theorem site_bound {f : Formula} {i k : Nat} (e : k<span f i) :
    site f i k<f.clauses := (sites_mem.mp (at_site e).1).1

theorem sum_filter {α : Type} (xs : List α) (P : α → Bool) :
    ((xs.filter P).length : Int)=isum (fun i => if P i then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons,isum]
    split <;> simp [ih,Int.add_comm]

theorem isum_le {α : Type} {xs : List α} {f g : α → Int}
    (le : ∀ x, x ∈ xs → f x≤g x) : isum f xs ≤ isum g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [isum,isum]
    exact Int.add_le_add (le _ (List.mem_cons_self _ _))
      (ih (fun j m => le j (List.mem_cons.mpr (Or.inr m))))

def slotsUsed (f : Formula) (k : Nat) : Int :=
  isum (fun i => (span f i : Int)) (nums k)

theorem slot_cap {f : Formula} (h : narrow f) :
    slotsUsed f f.vars ≤ 3*(f.clauses : Int) := by
  unfold slotsUsed span sites
  simp only [sum_filter]
  rw [isum_exchange]
  have e : 3*(f.clauses : Int)=isum (fun _ => (3 : Int)) (nums f.clauses) := by
    rw [isum_const,nums_len,Int.mul_comm]
  rw [e]
  apply isum_le
  intro j hj
  obtain ⟨ps,l,c⟩ := h _ (nums_mem.mp hj)
  let q := fun i => touches f i j
  have sub : ∀ i, i ∈ (nums f.vars).filter q → i ∈ ps.map Prod.fst := by
    intro i m
    have a := (List.mem_filter.mp m).2
    simp only [q,touches,Bool.or_eq_true] at a
    rcases a with a|a <;> exact List.mem_map.mpr ⟨_,c _ _ a,rfl⟩
  have b := uniq_size (uniq_filter (nums_uniq _) q) sub
  rw [List.length_map] at b
  rw [←sum_filter (nums f.vars) q]
  omega

#print axioms site_eq
#print axioms slot_cap
end LoopLock.Sparse
