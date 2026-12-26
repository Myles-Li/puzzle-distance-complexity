-- SPDX-License-Identifier: MIT
-- 把全盘每一条要执行的洪泛都对应到一个明确的任务，汇总其计数。
import GrowCost

namespace Upper.Rates
theorem term_le {α : Type} {x : α} {xs : List α} (f : α → Nat) (hx : x ∈ xs) :
    f x ≤ sum f xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [sum]
    rcases List.mem_cons.mp hx with rfl|tail
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)
end Upper.Rates

namespace Upper.Forge.Survey
open TileCharge Pipe Effort Rates
open Grid (Kit Post)

variable {s : Survey} {r : Kit} {n j : Nat} {u : Post} {f : Lookup}

def job (s : Survey) (r : Kit) (j : Nat) (b : Bool) : Task :=
  if j=r.P then
    ⟨s.sites r j b false,.middle r.plan.depth (count r),Stair.bend r.plan.depth (count r)⟩
  else if j=r.Q false then
    ⟨s.sites r j b false,.side r.size.R,(Bend.adjusted r false).mesh⟩
  else if j=r.Q true then
    ⟨s.sites r j b true,.side r.size.R,(Bend.adjusted r true).mesh⟩
  else match r.post j with
    | none =>
      let xs := s.sites r j b false
      let p := firstSite xs
      ⟨xs,.lone p,.grid p⟩
    | some t =>
      let p := Diagonal.seat (t.anchor r.size) b
      ⟨s.sites r j b t.cut.axis,.lone p,.grid p⟩

theorem job_primary (s : Survey) (r : Kit) : (s.job r r.P false).run.out = s.primary r := by
  rw [Task.eq,job,if_pos rfl]
  rfl

theorem job_stem (s : Survey) (h : Spec r n) (i : Bool) :
    (s.job r (r.Q i) false).run.out = s.stem r i := by
  obtain ⟨no,side⟩ := h.branch_name i
  rw [Task.eq,job,if_neg (Ne.symm no)]
  cases i
  · rw [if_pos rfl];rfl
  change r.Q true ≠ r.Q false at side
  rw [if_neg side,if_pos rfl]
  rfl

theorem job_plain (s : Survey) (h : Spec r n) (mem : j ∈ r.rest) (tag : r.post j = none) :
    (s.job r j false).run.out = s.plain r j := by
  obtain ⟨off,side⟩ := h.old mem
  rw [Task.eq,job,if_neg off,if_neg (side false),if_neg (side true),tag]
  rfl

theorem job_twin (s : Survey) (h : Spec r n) (tag : r.post j = some u) (b : Bool) :
    (s.job r j b).run.out = s.twin r j u b := by
  obtain ⟨off,side⟩ := h.old (h.marks _ _ tag).1
  rw [Task.eq,job,if_neg off,if_neg (side false),if_neg (side true),tag]
  rfl

theorem job_size (s : Survey) (r : Kit) (j : Nat) (b : Bool) :
    (s.job r j b).list.length = (s.sites r j b false).length := by
  unfold job
  split
  · rfl
  split
  · rfl
  split
  · simp only [sites,List.length_map]
  cases r.post j <;> simp only [sites,List.length_map]

#print axioms job_primary
#print axioms job_stem
#print axioms job_plain
#print axioms job_twin

def bills (s : Survey) (r : Kit) (j : Nat) :=
  (s.job r j false).run.cost + (s.job r j true).run.cost

theorem bill_bound (s : Survey) (r : Kit) (j : Nat) {N : Nat} (le : s.bothSlots r j ≤ N) :
    s.bills r j ≤ s.bothSlots r j*(passPrice N+1)+4 := by
  have bound (b : Bool) :
      (s.job r j b).run.cost ≤ (s.sites r j b false).length*(passPrice N+1)+2 := by
    rw [← job_size]
    apply Task.bound
    rw [job_size]
    exact Nat.le_trans (slot_le _ _ _ _ _) le
  have lo := bound false
  have hi := bound true
  rw [bills,bothSlots,Nat.add_mul]
  omega

theorem count_ids (h : Spec r n) : r.ids.length ≤ n := by
  have b := (spread h).2.2
  have c := extent_cast r
  have room := h.room
  omega

def price (n : Nat) := n*n*(passPrice (n*n)+1)+n*4

theorem bills_bound (h : Spec r n) (cap : sum (s.bothSlots r) r.ids ≤ n*n) :
    sum (s.bills r) r.ids ≤ price n := by
  have bound (j : Nat) (mem : j ∈ r.ids) :=
    bill_bound s r j (Nat.le_trans (term_le _ mem) cap)
  have cmp := sum_mono (a := s.bills r)
    (b := fun j => s.bothSlots r j*(passPrice (n*n)+1)+4) bound
  rw [sum_plus,sum_times,sum_const] at cmp
  exact Nat.le_trans cmp (Nat.add_le_add (Nat.mul_le_mul_right _ cap)
    (Nat.mul_le_mul_right _ (count_ids h)))

theorem cached_bills (h : Spec r n) (names : Named r) (ok : Correct r f) :
    sum ((cached r n f).out.bills r) r.ids ≤ price n :=
  bills_bound h (cached_total h names ok)

#print axioms bills_bound
#print axioms cached_bills

-- MARKER
end Upper.Forge.Survey
