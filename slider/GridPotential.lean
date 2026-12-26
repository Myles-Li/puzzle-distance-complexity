-- SPDX-License-Identifier: MIT
import GridRows

/-!
把两词在已选行上相同的次数取二的幂作为权。平均追加一行后，
每对不同输入的权只乘 3/2，故存在一行使总权增长不超过此值。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost Valley
variable {m n : Nat}

abbrev Matrix (m n : Nat) := Fin n → Bits m

def extend (a : Bits m) (c : Matrix m n) : Matrix m (n+1) := Fin.cases a c
def enc (c : Matrix m n) (x : Bits m) : Bits n := fun i => parity m (c i) x

theorem dist_step (a : Bits m) (c : Matrix m n) (x y : Bits m) :
    distance (enc (extend a c) x) (enc (extend a c) y) =
      (parity m a x != parity m a y).toNat + distance (enc c x) (enc c y) := by
  unfold distance count
  rw [SwitchCost.total]
  simp only [miss,enc,extend,Fin.cases_zero,Fin.cases_succ]

abbrev Pair (m : Nat) := Bits m × Bits m

def pairs (m : Nat) := (words m).bind (fun x => (words m).map (fun y => (x,y)))

theorem pairs_size (m : Nat) : (pairs m).length = 2^m*2^m := by
  unfold pairs
  rw [bindSize _ _ (2^m) (fun _ => by rw [List.length_map,words_size]),words_size]

theorem pairs_all (x y : Bits m) : (x,y) ∈ pairs m :=
  (inBind _ _ _).mpr ⟨x,((words_list _).2 _).mpr trivial,
    List.mem_map.mpr ⟨y,((words_list _).2 _).mpr trivial,rfl⟩⟩

def weight (c : Matrix m n) (p : Pair m) :=
  if distance p.1 p.2 = 0 then 0 else 2^(n-distance (enc c p.1) (enc c p.2))

def energy (c : Matrix m n) := sum (weight c) (pairs m)

theorem weight_step (a : Bits m) (c : Matrix m n) (p : Pair m) :
    weight (extend a c) p = weight c p * gain p.1 p.2 a := by
  unfold weight
  rw [dist_step]
  by_cases eq : distance p.1 p.2 = 0
  · simp [eq]
  simp only [if_neg eq,gain]
  have bd := ham_upper (enc c p.1) (enc c p.2)
  by_cases same : parity m a p.1 = parity m a p.2
  · rw [if_pos same,same]
    simp only [bne_self_eq_false,Bool.toNat_false,Nat.zero_add]
    rw [show n+1-distance (enc c p.1) (enc c p.2) =
      n-distance (enc c p.1) (enc c p.2)+1 by omega,Nat.pow_succ]
  rw [if_neg same,show (parity m a p.1 != parity m a p.2) = true by simp [same]]
  simp only [Bool.toNat_true,Nat.mul_one]
  congr 1
  omega

theorem average (c : Matrix m n) (p : Pair m) :
    2*sum (fun a => weight (extend a c) p) (words m) = 2^m*(3*weight c p) := by
  by_cases eq : p.1=p.2
  · simp [weight,eq,ham_refl,sum_const]
  simp only [weight_step,sum_mul]
  rw [Nat.mul_left_comm,balanced _ _ eq]
  exact Nat.mul_comm _ _ |>.trans (by rw [Nat.mul_comm 3,Nat.mul_assoc])

theorem average_all (c : Matrix m n) :
    sum (fun a => 2*energy (extend a c)) (words m) = 2^m*(3*energy c) := by
  simp only [energy,sum_mul]
  rw [exchange (fun a => weight (extend a c)) (words m) (pairs m)]
  rw [← sum_mul]
  simp only [average,sum_mul]

theorem improve (c : Matrix m n) : ∃ a, 2*energy (extend a c) ≤ 3*energy c := by
  apply Classical.byContradiction
  intro none
  have bad (a : Bits m) : 3*energy c+1 ≤ 2*energy (extend a c) :=
    Nat.lt_of_not_le (fun yes => none ⟨a,yes⟩)
  have wrong := sum_bound (f := fun _ => 3*energy c+1)
    (g := fun a => 2*energy (extend a c)) (words m) bad
  rw [sum_const,words_size,average_all,Nat.succ_mul,Nat.mul_comm (3*energy c)] at wrong
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  omega

#print axioms weight_step
#print axioms average
#print axioms average_all
#print axioms improve

def pick (c : Matrix m n) : List (Bits m) → Bits m
  | [] => zeros m
  | a::xs => if 2*energy (extend a c) ≤ 3*energy c then a else pick c xs

theorem pick_ok (c : Matrix m n) (xs : List (Bits m)) (a : Bits m) (hit : a ∈ xs)
    (ok : 2*energy (extend a c) ≤ 3*energy c) :
    2*energy (extend (pick c xs) c) ≤ 3*energy c := by
  induction xs with
  | nil => contradiction
  | cons r xs ih =>
    rw [pick]
    split
    · assumption
    next no =>
      rcases List.mem_cons.mp hit with eq|mem
      · subst r; contradiction
      exact ih mem

def greedy (m : Nat) : (n : Nat) → Matrix m n
  | 0 => Fin.elim0
  | n+1 =>
    let c := greedy m n
    extend (pick c (words m)) c

theorem energy_bound (m n : Nat) :
    2^n*energy (greedy m n) ≤ 3^n*(2^m*2^m) := by
  induction n with
  | zero =>
    have cap : ∀ p : Pair m, weight (greedy m 0) p ≤ 1 := by
      intro p
      unfold weight
      split <;> simp
    have h := sum_bound (g:=fun _ => 1) (pairs m) cap
    rw [sum_const,pairs_size,Nat.one_mul] at h
    simp only [Nat.pow_zero,Nat.one_mul]
    exact h
  | succ n ih =>
    obtain ⟨a,yes⟩ := Grid.Dense.improve (greedy m n)
    have next := pick_ok _ (words m) _ (((words_list m).2 _).mpr trivial) yes
    have bound := Nat.mul_le_mul_left (2^n) next
    rw [greedy,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (3^n) 3,
      Nat.mul_assoc]
    rw [Nat.mul_left_comm (2^n) 3] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_left 3 ih)

#print axioms energy_bound


theorem strict_power {a b m : Nat} (le : a < b) (pos : 0 < m) : a^m < b^m := by
  have good : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) le
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    have weak : a^m ≤ b^m := by
      by_cases z : m=0
      · rw [z]; exact Nat.le_refl _
      exact Nat.le_of_lt (ih (Nat.pos_of_ne_zero z))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a weak)
      (Nat.mul_lt_mul_of_pos_left le (Nat.pow_pos good))

theorem numeric (m : Nat) (pos : 0<m) :
    3^(18*m)*(2^m*2^m) < 2^(18*m)*2^(14*m) := by
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow]
  exact strict_power (by decide) pos

abbrev length (m : Nat) := 18*m
abbrev radius (m : Nat) := 2*m

def basis (m : Nat) : Matrix m (length m) := greedy m _
def code (x : Bits m) : Bits (length m) := enc (basis m) x

theorem separated {x y : Bits m} (ne : x ≠ y) : 2*radius m < distance (code x) (code y) := by
  have pos : 0<m := by
    cases m with
    | zero => exact False.elim (ne (funext (fun i => Fin.elim0 i)))
    | succ => exact Nat.succ_pos _
  have cap := Nat.lt_of_le_of_lt (energy_bound m (18*m)) (numeric m pos)
  have low := bounded_by_sum _ (weight (basis m)) (pairs_all x y)
  change weight (basis m) (x,y) ≤ energy (basis m) at low
  have err : distance x y ≠ 0 := fun z => ne (ham_zero.mp z)
  simp only [weight,if_neg err] at low
  apply Nat.lt_of_not_le
  intro short
  have large : 14*m ≤ length m - distance (code x) (code y) := by
    unfold radius at short
    unfold length
    omega
  have pow := Nat.pow_le_pow_right (by decide : 2 > 0) large
  exact Nat.not_le.mpr cap (Nat.mul_le_mul_left _ (Nat.le_trans pow low))

#print axioms separated

end Grid.Dense
