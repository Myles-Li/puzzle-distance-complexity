-- SPDX-License-Identifier: MIT
import Init

/- 标记管错向费用与最大最小值的抽象证明。
   几何提供分量归属、无接触时的首次入口约束和逐块计费。
   下文证明同一外格不会重复收费、短路径阈值等价、重复位消除误配。 -/

namespace SwitchCost

def total : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

variable {n m : Nat}

theorem mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [total]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem total_one (n : Nat) : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih, Nat.add_comm]

theorem total_add (f g : Fin n → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem commute (a : Fin n → Fin m → Nat) :
    total n (fun i => total m (a i)) = total m (fun j => total n (fun i => a i j)) := by
  induction n with
  | zero => simp [total, total_zero]
  | succ n ih =>
    simp only [total]
    rw [total_add, ih (fun i => a i.succ)]

theorem below (f : Fin n → Nat) (i : Fin n) : f i ≤ total n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [total]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih (fun k => f k.succ) j) (Nat.le_add_left _ _)

abbrev Bits (n : Nat) := Fin n → Bool

def count (b : Bits n) := total n (fun i => (b i).toNat)

theorem unique_count (a : Bits n) (h : ∀ i j, a i = true → a j = true → i = j) :
    count a ≤ 1 := by
  unfold count
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [total]
    cases k : a 0 with
    | false =>
      have tail := ih (fun i => a i.succ) (by
        intro i j hi hj
        exact Fin.succ_inj.mp (h i.succ j.succ hi hj))
      simpa using tail
    | true =>
      have tail : ∀ i : Fin n, (a i.succ).toNat ≤ 0 := by
        intro i
        cases q : a i.succ
        · exact Nat.zero_le _
        · exact False.elim ((Fin.succ_ne_zero i) (h i.succ 0 q k))
      have t := mono tail
      rw [total_zero] at t
      exact Nat.add_le_add_left t 1

def miss (x y : Bits n) (i : Fin n) := x i != y i

def distance (x y : Bits n) := count (miss x y)

-- 每个外格只能给一根管报账。不同开关管属于匹配，保证这种唯一性。
theorem charge {z b wrong : Bits n} (claim : Fin n → Fin m → Bool)
    (single : ∀ j i k, claim i j = true → claim k j = true → i = k)
    (cover : ∀ i, z i ≠ b i → wrong i = true ∨ ∃ j, claim i j = true) :
    distance z b ≤ count wrong + m := by
  let a := fun (i : Fin n) (j : Fin m) => (claim i j).toNat
  have row : ∀ i, (miss z b i).toNat ≤ (wrong i).toNat + total m (a i) := by
    intro i
    by_cases h : z i = b i
    · simp [miss, h]
    · have bound : (miss z b i).toNat ≤ 1 := by cases miss z b i <;> decide
      rcases cover i h with k | ⟨j, k⟩
      · rw [k]
        exact Nat.le_trans bound (Nat.le_add_right _ _)
      · have v := below (a i) j
        have e : a i j = 1 := by simp [a, k]
        omega
  have col : ∀ j, total n (fun i => a i j) ≤ 1 :=
    fun j => unique_count (fun i => claim i j) (single j)
  have h := mono row
  rw [total_add, commute a] at h
  have g := mono col
  rw [total_one] at g
  exact Nat.le_trans h (Nat.add_le_add_left g _)

-- 在指明的低费范围内，给出实际走法能抽取同一棵树及其全部错门。
def Extract (base fixed : Nat) (z b : Bits n) (cost len : Nat) : Prop :=
  ∃ (H F : Nat) (wrong : Bits n) (claim : Fin n → Fin F → Bool),
    base + cost + F ≤ H ∧
    fixed + 2 * H + 2 * count wrong ≤ len ∧
    (∀ j i k, claim i j = true → claim k j = true → i = k) ∧
    (∀ i, z i ≠ b i → wrong i = true ∨ ∃ j, claim i j = true)

theorem bill {base fixed cost len : Nat} {z b : Bits n}
    (h : Extract base fixed z b cost len) :
    fixed + 2 * (base + cost + distance z b) ≤ len := by
  obtain ⟨H, F, wrong, claim, left, right, single, cover⟩ := h
  have v := charge (z:=z) (b:=b) (wrong:=wrong) claim single cover
  omega

-- Tree 的元素就是完整证书，允许若干证书投影为完全相同的码字。
theorem threshold {Tree : Type} {base fixed cap : Nat} {z : Bits n}
    (bits : Tree → Bits n) (cost : Tree → Nat) (walk : Nat → Prop)
    (build : ∀ t, walk (fixed + 2 * (base + cost t + distance z (bits t))))
    (extract : ∀ len, walk len → len ≤ cap →
       ∃ t, Extract base fixed z (bits t) (cost t) len)
    (any : ∃ t, fixed + 2 * (base + cost t + distance z (bits t)) ≤ cap)
    (L : Nat) :
    (∃ len, walk len ∧ len ≤ L) ↔
    (∃ t, fixed + 2 * (base + cost t + distance z (bits t)) ≤ L) := by
  constructor
  · rintro ⟨len, p, s⟩
    by_cases h : len ≤ cap
    · obtain ⟨t, ht⟩ := extract len p h
      exact ⟨t, Nat.le_trans (bill ht) s⟩
    · obtain ⟨t, ht⟩ := any
      exact ⟨t, by omega⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, build t, ht⟩

theorem complement (a : Bits n) : count a + count (fun i => !(a i)) = n := by
  unfold count
  rw [← total_add]
  have eq : (fun i => (a i).toNat + (!a i).toNat) = (fun _ : Fin n => 1) := by
    funext i
    cases a i <;> rfl
  rw [eq, total_one]

abbrev Wide (n m : Nat) := Fin n → Bits (2*m+1)

def copy (x : Bits n) (m : Nat) : Wide n m := fun i _ => x i

def decode (z : Wide n m) : Bits n := fun i => decide (m < count (z i))

def wideDist (z b : Wide n m) := total n (fun i => distance (z i) (b i))

theorem wide_refl (z : Wide n m) : wideDist z z = 0 := by
  simp [wideDist, distance, miss, count, total_zero]

theorem majority (b : Bits (2*m+1)) (v : Bool) (h : v ≠ decide (m < count b)) :
    m < distance (fun _ => v) b := by
  cases v
  · have big : m < count b := by
      apply Classical.byContradiction
      intro bad
      exact h (by simp [bad])
    have eq : miss (fun _ => false) b = b := by
      funext i
      simp [miss]
    rwa [distance, eq]
  · have small : ¬ m < count b := fun k => h (by simp [k])
    have eq : miss (fun _ => true) b = (fun i => !(b i)) := by
      funext i
      simp [miss]
    rw [distance, eq]
    have := complement b
    omega

theorem decode_near (x : Bits n) (b : Wide n m) (h : wideDist (copy x m) b ≤ m) :
    x = decode b := by
  funext i
  apply Classical.byContradiction
  intro bad
  have left := majority (m:=m) (b i) (x i) bad
  have right := below (fun j => distance ((copy x m) j) (b j)) i
  change distance (fun _ => x i) (b i) ≤ wideDist (copy x m) b at right
  omega

-- 对每个 T≤M 证明最坏费用阈值的等价。全称变量是独立门位的全部取值。
theorem worst {Y : Type} (R : Bits n → Y → Prop) (cost : Bits n → Y → Nat)
    (T : Nat) (small : T ≤ m) :
    (∀ x, ∃ y, R x y ∧ cost x y ≤ T) ↔
    (∀ z : Wide n m, ∃ b y, R (decode b) y ∧ cost (decode b) y + wideDist z b ≤ T) := by
  constructor
  · intro zall z
    obtain ⟨y, h, s⟩ := zall (decode z)
    exact ⟨z, y, h, by rwa [wide_refl, Nat.add_zero]⟩
  · intro hall x
    obtain ⟨b, y, h, s⟩ := hall (copy x m)
    rw [decode_near x b (by omega)]
    exact ⟨y, h, by omega⟩

end SwitchCost

#print axioms SwitchCost.charge
#print axioms SwitchCost.bill
#print axioms SwitchCost.threshold
#print axioms SwitchCost.majority
#print axioms SwitchCost.decode_near
#print axioms SwitchCost.worst

