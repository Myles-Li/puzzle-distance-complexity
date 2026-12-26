-- SPDX-License-Identifier: MIT
-- 全部管、半管一起计数。同一条粗格边由唯一管拥有，不能把整盘面积重复乘上管数。
import RouteArea

namespace Upper.Rates
open TileCharge
variable {α : Type} {a b : α → Nat} {xs : List α}

def sum (w : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => w x + sum w xs

theorem sum_mono (h : ∀ x ∈ xs, a x ≤ b x) : sum a xs ≤ sum b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons.mpr (.inr hy))))

theorem sum_plus (a b : α → Nat) (xs : List α) :
    sum (fun x => a x+b x) xs = sum a xs + sum b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,sum,sum,ih];omega

theorem sum_times (a : α → Nat) (k : Nat) (xs : List α) :
    sum (fun x => a x*k) xs = sum a xs*k := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,sum,ih,Nat.add_mul]

theorem sum_const (k : Nat) (xs : List α) : sum (fun _ => k) xs = xs.length*k := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem sum_sq (a : α → Nat) (xs : List α) :
    sum (fun x => a x*a x) xs ≤ sum a xs*sum a xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [sum,sum,Nat.add_mul,Nat.mul_add,Nat.mul_add (sum a xs)]
    have := Nat.zero_le (a x*sum a xs)
    have := Nat.zero_le (sum a xs*a x)
    omega

variable {ids : List Nat} {f : α → Nat → Bool}

def hit (f : α → Nat → Bool) (x : α) (j : Nat) := if f x j then 1 else 0

theorem hits (du : Junction.distinct ids) (unq : ∀ x j k, f x j = true → f x k = true → j = k)
    (x : α) : sum (hit f x) ids ≤ 1 := by
  induction ids with
  | nil => exact Nat.zero_le _
  | cons j ids ih =>
    rw [sum,hit]
    split
    · next yes =>
      have off : sum (hit f x) ids ≤ sum (fun _ => 0) ids := by
        apply sum_mono
        intro k hk
        have no : f x k ≠ true := fun h => du.1 (unq x k j h yes ▸ hk)
        simp [hit,no]
      rw [sum_const,Nat.mul_zero] at off
      omega
    rw [Nat.zero_add]
    exact ih du.2

theorem fractions (du : Junction.distinct ids)
    (unq : ∀ x j k, f x j = true → f x k = true → j = k) (xs : List α) :
    sum (fun j => (xs.filter (fun x => f x j)).length) ids ≤ xs.length := by
  induction xs with
  | nil => simp only [List.filter,List.length_nil,sum_const,Nat.mul_zero,Nat.le_refl]
  | cons x xs ih =>
    have eq (j : Nat) : ((x::xs).filter (fun y => f y j)).length =
        hit f x j + (xs.filter (fun y => f y j)).length := by
      rw [List.filter,hit]
      cases f x j <;> simp <;> omega
    simp only [eq,sum_plus,List.length_cons]
    have t : sum (fun j => hit f x j) ids ≤ 1 := hits du unq x
    exact Nat.le_trans (Nat.add_le_add t ih) (Nat.le_of_eq (Nat.add_comm _ _))

#print axioms fractions
#print axioms sum_sq
end Upper.Rates

namespace Upper.Forge.Survey
open TileCharge Rates
open Grid (Kit)
variable {r : Kit} {s : Survey} {n j : Nat} {b i : Bool} {f : Lookup}

def extent (r : Kit) := r.size.L.toNat

theorem extent_cast (r : Kit) : (extent r : Int) = r.size.L :=
  Int.toNat_of_nonneg (Int.le_of_lt r.size.positive)

theorem spread (h : Spec r n) :
    spanOf r n * extent r ≤ 2*n ∧ 8*spanOf r n ≤ n ∧ r.ids.length ≤ extent r := by
  have pos := r.size.positive
  have room := h.room
  have cc := extent_cast r
  have hh : 16 ≤ extent r := by
    have := r.size.thick
    have := r.size.wide
    omega
  have full : spanOf r n * extent r ≤ 2*n := by
    have quot := Int.toNat_of_nonneg (Int.ediv_nonneg (a := (n:Int)) (by omega) (Int.le_of_lt pos))
    have part : ((n:Int)/r.size.L) * r.size.L ≤ (n:Int) :=
      (Int.le_ediv_iff_mul_le pos).mp (Int.le_refl _)
    have lift : ((spanOf r n * extent r:Nat):Int) = ((n:Int)/r.size.L) * r.size.L + r.size.L := by
      simp only [spanOf,Int.natCast_mul,Int.natCast_add,quot,cc,Int.add_mul,Int.one_mul,Int.natCast_one]
    omega
  have thin := Nat.mul_le_mul_left (spanOf r n) hh
  rw [Nat.mul_comm _ 16] at thin
  refine ⟨full,by omega,?_⟩
  have wide := r.size.wide
  have budget := h.frame.room
  have total := h.total
  have rate : 1 ≤ r.plan.rate := by
    unfold Physical.RootPlan.rate Physical.RootPlan.D Physical.RootPlan.scale
    omega
  have fixed : r.t ≤ r.plan.fixed := Nat.le_mul_of_pos_left r.t rate
  unfold Physical.RootPlan.allowance at budget
  omega

#print axioms spread

theorem line_size (ok : s.Ok r) (h : Spec r n) (j : Nat) (b : Bool) (e : Segment) :
    (s.line r j b e).length ≤ extent r := by
  unfold line
  rw [ok.start_eq,ok.stop_eq]
  split
  · rw [sweep_len]
    obtain ⟨lo,hi,le,_⟩ := span h j b e
    have l := Grid.trim_ge r.drawing r.plan e.low
    have g := Grid.trim_ge r.drawing r.plan e.high
    have cc := extent_cast r
    have positive := r.size.positive
    have count := Int.toNat_of_nonneg (show 0 ≤ (rear r j b e-front r j b e)/4 from by omega)
    omega
  exact Nat.zero_le _

theorem slot_size (ok : s.Ok r) (h : Spec r n) (j : Nat) (b i : Bool) :
    (s.sites r j b i).length ≤ (s.edges j).length * extent r := by
  rw [sites,List.length_map]
  generalize s.edges j = es
  induction es with
  | nil => simp [collect]
  | cons e es ih =>
    rw [collect,List.length_append,List.length_cons,Nat.succ_mul]
    have := line_size ok h j b e
    omega

def bothSlots (s : Survey) (r : Kit) (j : Nat) :=
  (s.sites r j false false).length + (s.sites r j true false).length

theorem slot_le (s : Survey) (r : Kit) (j : Nat) (b i : Bool) :
    (s.sites r j b i).length ≤ s.bothSlots r j := by
  simp only [bothSlots,sites,List.length_map]
  cases b <;> omega

theorem edges_total (h : Spec r n) (ok : Correct r f) :
    let d := spanOf r n
    sum (fun j => ((scan r n f).edges j).length) r.ids ≤ 2*(d*d) := by
  have owner (e : Segment) (i j : Nat) (x : f e.low e.high i = true)
      (y : f e.low e.high j = true) : i=j :=
    h.drawing.owner _ _ _ _ ((ok _ _ _).mp x) ((ok _ _ _).mp y)
  exact Nat.le_trans (fractions (f := fun (e : Segment) j => f e.low e.high j)
    h.distinct owner (candidates (spanOf r n))) (Nat.le_of_eq (candidates_size _))

theorem slot_envelope (h : Spec r n) :
    let d := spanOf r n
    4*(d*d)*extent r ≤ n*n := by
  obtain ⟨wide,thin,_⟩ := spread h
  let d := spanOf r n
  have a := Nat.mul_le_mul_left (4*d) wide
  have b := Nat.mul_le_mul_right n thin
  rw [← Nat.mul_assoc, Nat.mul_assoc 4 d d, ← Nat.mul_assoc (4*d) 2, Nat.mul_comm (4*d) 2,
    ← Nat.mul_assoc 2 4] at a
  exact Nat.le_trans a b

theorem slot_total (h : Spec r n) (names : Named r) (ok : Correct r f) :
    sum ((scan r n f).bothSlots r) r.ids ≤ n*n := by
  let s := scan r n f
  have limits (j : Nat) (_ : j ∈ r.ids) : s.bothSlots r j ≤
      (s.edges j).length * extent r + (s.edges j).length * extent r :=
    Nat.add_le_add (slot_size (scan_ok h names ok) h j false false)
      (slot_size (scan_ok h names ok) h j true false)
  have counted := sum_mono (a := s.bothSlots r) (b := fun j =>
    (s.edges j).length * extent r + (s.edges j).length * extent r) limits
  rw [sum_plus,sum_times] at counted
  have su : sum (fun j => (s.edges j).length) r.ids ≤ 2*(spanOf r n*spanOf r n) := edges_total h ok
  have bulk := Nat.mul_le_mul_right (extent r) su
  have cap := slot_envelope h
  dsimp only at cap
  rw [Nat.mul_assoc 4] at cap
  rw [Nat.mul_assoc 2] at bulk
  exact Nat.le_trans counted (by omega)

#print axioms slot_total
#print axioms edges_total

-- 为每管两次读取边表，并对每个格点穷举所有东管和南管编号。
-- 该预算允许短路失败时完整扫描。单位为一次粗格边查询。
def lookupBudget (r : Kit) (n : Nat) :=
  let d := spanOf r n
  let m := r.ids.length
  4*(d*d)*m + (d*d)*m + (d*d)*(m*m)

theorem lookup_bound (h : Spec r n) : lookupBudget r n ≤ 6*(n*n) := by
  let d := spanOf r n
  let m := r.ids.length
  obtain ⟨full,_,few⟩ := spread h
  have cap : 4*(d*d)*m ≤ n*n :=
    Nat.le_trans (Nat.mul_le_mul_left _ few) (slot_envelope h)
  have short : d*m ≤ 2*n := Nat.le_trans (Nat.mul_le_mul_left _ few) full
  have product := Nat.mul_le_mul short short
  rw [Nat.mul_assoc d m,Nat.mul_left_comm m d,← Nat.mul_assoc d d,
    Nat.mul_assoc 2 n,Nat.mul_left_comm n 2,← Nat.mul_assoc 2 2] at product
  rw [Nat.mul_assoc 4] at cap
  have first : d*d*m ≤ n*n := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) cap
  change 4*(d*d)*m + (d*d)*m + (d*d)*(m*m) ≤ 6*(n*n)
  rw [Nat.mul_assoc 4]
  omega

#print axioms lookup_bound

-- MARKER
end Upper.Forge.Survey
