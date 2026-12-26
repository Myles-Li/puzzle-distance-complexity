-- SPDX-License-Identifier: MIT
import SwitchCost

/-!
普通滑块精确归约第六、七节的后半链。
上游接口只要求给满足赋值造一条等长路径，及从费用范围内的真实路径提取不劣见证。
没有把最短距离公式、最坏值公式或数值函数归约作为上游假设。
-/
namespace PuzzleLogic
open SwitchCost

variable {P W Y X : Type} {s : Nat}

/-- P 是盘，W 是走法。具体单空格实例见 HammingPhysical。 -/
structure Rules (P W : Type) where
  valid : P → W → Prop
  size : W → Nat

variable {r : Rules P W} {p : P} {k t : Nat}

def Reach (r : Rules P W) (p : P) := ∃ w, r.valid p w
def Within (r : Rules P W) (p : P) (k : Nat) := ∃ w, r.valid p w ∧ r.size w ≤ k
def Exact (r : Rules P W) (p : P) (k : Nat) :=
  Within r p k ∧ ∀ w, r.valid p w → k ≤ r.size w
def Optimal (r : Rules P W) (p : P) (w : W) := r.valid p w ∧ Exact r p (r.size w)
def WorstLE (r : Rules P W) (C : P → Prop) (k : Nat) :=
  ∀ p, C p → Reach r p → Within r p k
/-- 没有可达补全时，最坏值按零计。 -/
def Worst (r : Rules P W) (C : P → Prop) (k : Nat) :=
  WorstLE r C k ∧ ∀ t, WorstLE r C t → k ≤ t
def Parses (H : Y → Prop) (v : Y → Nat) (k : Nat) :=
  (∃ y, H y ∧ v y = k) ∧ ∀ y, H y → k ≤ v y
def MaxMin (H : X → Y → Prop) (v : X → Y → Nat) (k : Nat) :=
  (∀ x, ∃ y, H x y ∧ v x y ≤ k) ∧ ∃ x, ∀ y, H x y → k ≤ v x y

theorem Within.mono (h : Within r p k) (le : k ≤ t) : Within r p t := by
  obtain ⟨w,v,b⟩ := h
  exact ⟨w,v,Nat.le_trans b le⟩

theorem Exact.value (h : Exact r p k) : ∃ w, r.valid p w ∧ r.size w=k := by
  obtain ⟨w,v,b⟩ := h.1
  exact ⟨w,v,Nat.le_antisymm b (h.2 w v)⟩

theorem Exact.threshold (h : Exact r p k) : Within r p t ↔ k ≤ t := by
  constructor
  · rintro ⟨w,v,b⟩
    exact Nat.le_trans (h.2 w v) b
  exact h.1.mono

theorem Exact.unique (h : Exact r p k) (g : Exact r p t) : k=t :=
  Nat.le_antisymm (h.threshold.mp g.1) (g.threshold.mp h.1)

theorem Exact.optimal (h : Exact r p k) {w : W} (v : r.valid p w) :
    Optimal r p w ↔ r.size w=k := by
  constructor
  · intro g
    exact g.2.unique h
  intro eq
  exact ⟨v,by rw [eq]; exact h⟩

theorem Exact.dp : Exact r p k ↔ Within r p k ∧ ¬∃ w, r.valid p w ∧ r.size w < k := by
  constructor
  · intro h
    exact ⟨h.1,fun ⟨w,v,b⟩ => Nat.not_lt.mpr (h.2 w v) b⟩
  rintro ⟨h,g⟩
  exact ⟨h,fun w v => Nat.le_of_not_lt (fun lt => g ⟨w,v,lt⟩)⟩

theorem Optimal.complement {w : W} : ¬Optimal r p w ↔
    (¬r.valid p w) ∨ ∃ u, r.valid p u ∧ r.size u < r.size w := by
  rw [Optimal,Exact.dp]
  by_cases v : r.valid p w
  · have q : Within r p (r.size w) := ⟨w,v,Nat.le_refl _⟩
    simp [v,q]
  simp [v]

variable {C : P → Prop}

theorem WorstLE.mono (h : WorstLE r C k) (le : k ≤ t) : WorstLE r C t :=
  fun p c g => (h p c g).mono le

theorem Worst.threshold (h : Worst r C k) : WorstLE r C t ↔ k ≤ t :=
  ⟨h.2 t,h.1.mono⟩

theorem Worst.unique (h : Worst r C k) (g : Worst r C t) : k=t :=
  Nat.le_antisymm (h.2 t g.1) (g.2 k h.1)

theorem Worst.empty (h : ∀ p, C p → ¬Reach r p) : Worst r C 0 :=
  ⟨fun p c g => False.elim (h p c g),fun _ _ => Nat.zero_le _⟩

theorem Worst.dp : Worst r C k ↔
    WorstLE r C k ∧ (k=0 ∨ ¬WorstLE r C (k-1)) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    by_cases hk : k=0
    · exact Or.inl hk
    exact Or.inr (fun bad => by have := h.2 _ bad; omega)
  rintro ⟨h,g⟩
  refine ⟨h,?_⟩
  intro t h'
  rcases g with eq | bad
  · omega
  exact Nat.le_of_not_lt (fun lt => bad (h'.mono (by omega)))

theorem over : ¬WorstLE r C k ↔ ∃ p, C p ∧ Reach r p ∧ ∀ w, r.valid p w → k < r.size w := by
  simp [WorstLE,Within]

theorem ham_refl (z : Bits s) : distance z z = 0 := by
  simp [distance,count,miss,total_zero]

theorem ham_at (a b : Bits s) {i : Fin s} (e : a i ≠ b i) : 1 ≤ distance a b := by
  have l := below (fun j => (miss a b j).toNat) i
  have h : (miss a b i).toNat=1 := by
    simp [miss,e]
  rw [h] at l
  exact l

theorem ham_zero {a b : Bits s} : distance a b=0 ↔ a=b := by
  constructor
  · intro h
    funext i
    apply Classical.byContradiction
    intro e
    have := ham_at a b (i:=i) e
    omega
  rintro rfl
  exact ham_refl _

theorem ham_upper (a b : Bits s) : distance a b ≤ s := by
  have t : ∀ i, (miss a b i).toNat ≤ 1 := by
    intro i
    cases miss a b i <;> decide
  have := mono t
  rwa [total_one] at this

variable {R : Bits s → Y → Prop} {K : Nat} {board : Bits s → P}

/-- 上游的命题接口。read 只在幂次有界的几何费用段内调用。 -/
structure Embed (r : Rules P W) (R : Bits s → Y → Prop) (K : Nat)
    (board : Bits s → P) : Prop where
  make : ∀ z q y, R q y → ∃ w, r.valid (board z) w ∧ r.size w = K+2*distance z q
  read : ∀ z w, r.valid (board z) w → r.size w ≤ K+2*s →
    ∃ q y, R q y ∧ K+2*distance z q ≤ r.size w

/-- 若上游另给可执行的编译和解码函数，可直接用这一更强接口。 -/
structure Engine (r : Rules P W) (R : Bits s → Y → Prop) (K : Nat)
    (board : Bits s → P) where
  encode : Bits s → Bits s → Y → W
  decode : Bits s → W → Bits s × Y
  legal : ∀ z q y, R q y →
    r.valid (board z) (encode z q y) ∧ r.size (encode z q y) = K+2*distance z q
  bound : ∀ z w, r.valid (board z) w → r.size w ≤ K+2*s →
    R (decode z w).1 (decode z w).2 ∧ K+2*distance z (decode z w).1 ≤ r.size w

theorem Engine.embed (a : Engine r R K board) : Embed r R K board :=
  ⟨fun z q y h => ⟨_,a.legal z q y h⟩,fun z w h b => ⟨_,_,a.bound z w h b⟩⟩

def Feasible (R : Bits s → Y → Prop) := ∃ q y, R q y
def Nearest (R : Bits s → Y → Prop) (z : Bits s) (j : Nat) :=
  (∃ q y, R q y ∧ distance z q=j) ∧ ∀ q y, R q y → j ≤ distance z q

theorem Embed.cap (a : Embed r R K board) (h : Feasible R) (z : Bits s) :
    Within r (board z) (K+2*s) := by
  obtain ⟨q,y,hq⟩ := h
  obtain ⟨w,u,e⟩ := a.make z q y hq
  exact ⟨w,u,by have := ham_upper z q; omega⟩

theorem Embed.reach (a : Embed r R K board) (h : Feasible R) (z : Bits s) :
    Reach r (board z) := by
  obtain ⟨w,v,_⟩ := a.cap h z
  exact ⟨w,v⟩

theorem Embed.extract (a : Embed r R K board) (h : Feasible R) {z w}
    (v : r.valid (board z) w) :
    ∃ q y, R q y ∧ K+2*distance z q ≤ r.size w := by
  by_cases b : r.size w ≤ K+2*s
  · exact a.read z w v b
  obtain ⟨q,y,hq⟩ := h
  exact ⟨q,y,hq,by have := ham_upper z q; omega⟩

theorem Embed.threshold (a : Embed r R K board) (h : Feasible R) (z : Bits s) (t : Nat) :
    Within r (board z) t ↔ ∃ q y, R q y ∧ K+2*distance z q ≤ t := by
  constructor
  · rintro ⟨w,v,d⟩
    obtain ⟨q,y,u,e⟩ := a.extract h v
    exact ⟨q,y,u,Nat.le_trans e d⟩
  rintro ⟨q,y,u,e⟩
  obtain ⟨w,v,d⟩ := a.make z q y u
  exact ⟨w,v,by omega⟩

theorem Embed.atBase (a : Embed r R K board) (h : Feasible R) (z : Bits s) :
    Within r (board z) K ↔ ∃ y, R z y := by
  rw [a.threshold h]
  constructor
  · rintro ⟨q,y,u,e⟩
    have eq := ham_zero.mp (show distance z q=0 by omega)
    exact ⟨y,eq.symm ▸ u⟩
  rintro ⟨y,u⟩
  exact ⟨z,y,u,by rw [ham_refl]; omega⟩

/-- 公式 (5) 的等号。 -/
theorem Embed.exact (a : Embed r R K board) (nonempty : Feasible R)
    (z : Bits s) (j : Nat) :
    Exact r (board z) (K+2*j) ↔ Nearest R z j := by
  constructor
  · intro e
    obtain ⟨w,v,eq⟩ := e.value
    obtain ⟨q,y,u,d⟩ := a.extract nonempty v
    have lower (q' : Bits s) (y' : Y) (t : R q' y') : j ≤ distance z q' := by
      obtain ⟨v',ok,c⟩ := a.make z q' y' t
      have := e.2 v' ok
      omega
    exact ⟨⟨q,y,u,by have := lower q y u; omega⟩,lower⟩
  rintro ⟨⟨q,y,u,eq⟩,lo⟩
  refine ⟨(a.threshold nonempty z _).mpr ⟨q,y,u,by omega⟩,?_⟩
  intro w v
  obtain ⟨q',y',ok,d⟩ := a.extract nonempty v
  have := lo q' y' ok
  omega

theorem Engine.decodeOptimal (a : Engine r R K board) (h : Feasible R) {z w}
    (opt : Optimal r (board z) w) :
    R (a.decode z w).1 (a.decode z w).2 ∧
    r.size w = K+2*distance z (a.decode z w).1 ∧
    ∀ q y, R q y → distance z (a.decode z w).1 ≤ distance z q := by
  have cap := opt.2.threshold.mp (a.embed.cap h z)
  obtain ⟨ok,d⟩ := a.bound z w opt.1 cap
  have lo (q : Bits s) (y : Y) (u : R q y) : r.size w ≤ K+2*distance z q := by
    have lower := opt.2.2 _ (a.legal z q y u).1
    rwa [(a.legal z q y u).2] at lower
  exact ⟨ok,by have := lo _ _ ok; omega,fun q y u => by have := lo q y u; omega⟩

#print axioms Exact.dp
#print axioms Optimal.complement
#print axioms Worst.dp
#print axioms Embed.threshold
#print axioms Embed.atBase
#print axioms Embed.exact
#print axioms Engine.decodeOptimal
end PuzzleLogic
