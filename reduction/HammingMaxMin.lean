-- SPDX-License-Identifier: MIT
import HammingCounting

/-! 任意多项式有界费用的最大最小、混合补全和第二层差类的两单位费用。 -/
namespace PuzzleLogic
open SwitchCost
variable {Y Z P W : Type} {r : Rules P W} {n m K : Nat}

/-- 方括号中是实际的自由开关个数，最后 m 位全部固定为零。 -/
abbrev Width (n m : Nat) := (2*m+1)*n
abbrev InputSize (n m : Nat) := Width n m + m
def askPrice (n m : Nat) (w : Repeated n m) : Bits (InputSize n m) := cat w (zeros m)
def decoded (n m : Nat) (q : Bits (InputSize n m)) : Bits n :=
  majorityRead n m (headPart (Width n m) m q)

def matrix (m : Nat) (H : Bits n → Y → Prop) (cost : Bits n → Y → Nat)
    (q : Bits (InputSize n m)) (y : Y) : Prop :=
  H (decoded n m q) y ∧
    tailPart (Width n m) m q=unary m (cost (decoded n m q) y)

variable {H : Bits n → Y → Prop} {cost : Bits n → Y → Nat}
         {b : Bits (InputSize n m) → P} {C : P → Prop}

theorem matrix_make (m : Nat) (cost : Bits n → Y → Nat)
    (w : Repeated n m) {y : Y} (ok : H (majorityRead n m w) y) :
    matrix m H cost (cat w (unary m (cost (majorityRead n m w) y))) y := by
  simp [matrix,decoded,ok,Width]

theorem matrix_feasible (m : Nat) (cost : Bits n → Y → Nat)
    (total : ∀ x, ∃ y, H x y) : Feasible (matrix m H cost) := by
  let w := repeatCode (zeros n) m
  obtain ⟨y,ok⟩ := total (majorityRead n m w)
  exact ⟨_,y,matrix_make m cost w ok⟩

theorem matrix_dist {q : Bits (InputSize n m)} {y : Y} (w : Repeated n m)
    (small : ∀ x y, H x y → cost x y ≤ m) (h : matrix m H cost q y) :
    distance (askPrice n m w) q =
      distance w (headPart (Width n m) m q) + cost (decoded n m q) y := by
  have e : q = cat (headPart (Width n m) m q) (unary m (cost (decoded n m q) y)) := by
    rw [←h.2,cat_both]
  calc
    _ = distance (askPrice n m w)
      (cat (headPart (Width n m) m q) (unary m (cost (decoded n m q) y))) :=
        congrArg (distance (askPrice n m w)) e
    _ = _ := by rw [askPrice,distance_cat,ham_unary (small _ _ h.1)]

/-- 对任意混合串都有候选 q=w，故费用不会高于其多数解码下的最优值。 -/
theorem mixedUpper (a : Embed r (matrix m H cost) K b)
    (small : ∀ x y, H x y → cost x y ≤ m)
    (w : Repeated n m) {y : Y} (ok : H (majorityRead n m w) y) :
    Within r (b (askPrice n m w)) (K+2*cost (majorityRead n m w) y) := by
  obtain ⟨path,legal,eq⟩ := a.make (askPrice n m w) _ _ (matrix_make m cost w ok)
  rw [askPrice,distance_cat,ham_refl,ham_unary (small _ _ ok),Nat.zero_add] at eq
  exact ⟨path,legal,Nat.le_of_eq eq⟩

/-- 全重复串的最优值逐点精确。即使允许 q 任意改写，多数变化也要多于 m 步错配。 -/
theorem repeatedLE (a : Embed r (matrix m H cost) K b)
    (small : ∀ x y, H x y → cost x y ≤ m)
    (total : ∀ x, ∃ y, H x y)
    (x : Bits n) (t : Nat) :
    Within r (b (askPrice n m (repeatCode x m))) t ↔
      ∃ y, H x y ∧ K+2*cost x y ≤ t := by
  constructor
  · intro good
    obtain ⟨q,y,h,cheap⟩ := (a.threshold (matrix_feasible m cost total) _ _).mp good
    rw [matrix_dist _ small h] at cheap
    by_cases near : distance (repeatCode x m) (headPart (Width n m) m q) ≤ m
    · have same : decoded n m q=x := majority_near x m _ near
      have ok := h.1
      rw [same] at cheap ok
      exact ⟨y,ok,by omega⟩
    obtain ⟨z,ok⟩ := total x
    exact ⟨z,ok,by have := small x z ok; omega⟩
  rintro ⟨y,h,c⟩
  have u := mixedUpper a small (repeatCode x m) (y:=y) (by rw [majority_repeat]; exact h)
  rw [majority_repeat] at u
  exact u.mono c

theorem matrixLE (a : Embed r (matrix m H cost) K b)
    (cube : Cube (fun w : Repeated n m => b (askPrice n m w)) C)
    (small : ∀ x y, H x y → cost x y ≤ m)
    (total : ∀ x, ∃ y, H x y) (t : Nat) :
    WorstLE r C t ↔ ∀ x, ∃ y, H x y ∧ K+2*cost x y ≤ t := by
  constructor
  · intro yes x
    exact (repeatedLE a small total x t).mp
      (yes _ (cube.ok (repeatCode x m)) (a.reach (matrix_feasible m cost total) _))
  intro yes p c _
  obtain ⟨w,rfl⟩ := cube.onto p c
  obtain ⟨y,u,cap⟩ := yes (majorityRead n m w)
  exact (mixedUpper a small w u).mono cap

/-- §7.2 公式 (8)。没有把最坏值可达或选择一致性当成另一个接口。 -/
theorem matrixValue (a : Embed r (matrix m H cost) K b)
    (cube : Cube (fun w : Repeated n m => b (askPrice n m w)) C)
    (small : ∀ x y, H x y → cost x y ≤ m) (total : ∀ x, ∃ y, H x y)
    {v : Nat} (h : MaxMin H cost v) : Worst r C (K+2*v) := by
  constructor
  · rw [matrixLE a cube small total]
    intro x
    obtain ⟨y,ok,d⟩ := h.1 x
    exact ⟨y,ok,by omega⟩
  intro t ht
  obtain ⟨x,lo⟩ := h.2
  obtain ⟨y,ok,cap⟩ := (matrixLE a cube small total t).mp ht x
  have := lo y ok
  omega

theorem metricMaxMin (a : Embed r (matrix m H cost) K b)
    (cube : Cube (fun w : Repeated n m => b (askPrice n m w)) C)
    (small : ∀ x y, H x y → cost x y ≤ m) (total : ∀ x, ∃ y, H x y)
    {v d : Nat} (h : MaxMin H cost v) (result : Worst r C d) : unprice K d=v := by
  rw [result.unique (matrixValue a cube small total h)]
  exact unprice_exact _ _

-- 两个独立的最大最小可以直接相加。用于 D₂ 的差类测试。
variable {s t : Nat}

def addPrices (f : Bits s → Y → Nat) (g : Bits t → Z → Nat)
    (x : Bits (s+t)) (w : Y × Z) : Nat :=
  f (headPart s t x) w.1 + g (tailPart s t x) w.2

def free {X Y : Type} (_ : X) (_ : Y) := True

theorem maxminAdd {f : Bits s → Y → Nat} {g : Bits t → Z → Nat} {i j : Nat}
    (a : MaxMin free f i) (c : MaxMin free g j) :
    MaxMin free (addPrices f g) (i+j) := by
  constructor
  · intro x
    obtain ⟨u,_,l⟩ := a.1 (headPart s t x)
    obtain ⟨v,_,z⟩ := c.1 (tailPart s t x)
    exact ⟨(u,v),trivial,Nat.add_le_add l z⟩
  obtain ⟨x,hx⟩ := a.2
  obtain ⟨y,hy⟩ := c.2
  refine ⟨cat x y,?_⟩
  rintro ⟨u,v⟩ _
  simp only [addPrices,cat_head,cat_tail]
  exact Nat.add_le_add (hx u trivial) (hy v trivial)

def AllYes (A : Bits s → Y → Bool) := ∀ x, ∃ y, A x y=true

def both (A : Bits s → Y → Bool) (B : Bits t → Z → Bool)
    (x : Bits (s+t)) (w : Y × Z) :=
  A (headPart s t x) w.1 && B (tailPart s t x) w.2

theorem allBoth (A : Bits s → Y → Bool) (B : Bits t → Z → Bool) :
    AllYes (both A B) ↔ AllYes A ∧ AllYes B := by
  constructor
  · intro all
    constructor
    · intro x
      obtain ⟨⟨u,v⟩,e⟩ := all (cat x (zeros t))
      simp [both] at e
      exact ⟨u,e.1⟩
    intro x
    obtain ⟨⟨u,v⟩,e⟩ := all (cat (zeros s) x)
    simp [both] at e
    exact ⟨v,e.2⟩
  rintro ⟨ha,hb⟩ x
  obtain ⟨y,u⟩ := ha (headPart s t x)
  obtain ⟨z,v⟩ := hb (tailPart s t x)
  exact ⟨(y,z),by simp [both,u,v]⟩

-- failed 是仅用于证明的真值指标。实际输出电路只计算 fine、both 和 addPrices。
noncomputable def failed (a : Prop) : Nat := @ite Nat a (Classical.propDecidable _) 0 1

def fine (A : Bits s → Y → Bool) (x : Bits s) (y : Y) : Nat := (!(A x y)).toNat

theorem fineAtMost (A : Bits s → Y → Bool) (x : Bits s) (y : Y) :
    fine A x y ≤ 1 := by
  unfold fine
  cases A x y <;> decide

theorem fineMax (A : Bits s → Y → Bool) (dummy : Y) :
    MaxMin free (fine A) (failed (AllYes A)) := by
  unfold failed
  by_cases h : AllYes A
  · rw [if_pos h]
    constructor
    · intro x
      obtain ⟨y,e⟩ := h x
      exact ⟨y,trivial,by simp [fine,e]⟩
    exact ⟨zeros s,fun _ _ => Nat.zero_le _⟩
  rw [if_neg h]
  refine ⟨fun x => ⟨dummy,trivial,fineAtMost A _ _⟩,?_⟩
  have bad : ∃ x, ∀ y, A x y≠true := by simpa [AllYes] using h
  obtain ⟨x,b⟩ := bad
  refine ⟨x,?_⟩
  intro y _
  have e := b y
  cases a : A x y <;> simp [a,fine] at e ⊢

def d2Cost (A : Bits s → Y → Bool) (B : Bits t → Z → Bool) :=
  addPrices (fine A) (fine (both A B))

theorem d2Small (A : Bits s → Y → Bool) (B : Bits t → Z → Bool)
    (x : Bits (s+(s+t))) (w : Y × (Y × Z)) : d2Cost A B x w ≤ 2 :=
  Nat.add_le_add (fineAtMost A _ _) (fineAtMost (both A B) _ _)

theorem d2Exact (A : Bits s → Y → Bool) (B : Bits t → Z → Bool) (dummy : Y × Z)
    {p : Bits (InputSize (s+(s+t)) 2) → P}
    (a : Embed r (matrix 2 free (d2Cost A B)) K p)
    (cube : Cube (fun w : Repeated (s+(s+t)) 2 => p (askPrice _ _ w)) C) :
    Worst r C (K+2) ↔ AllYes A ∧ ¬AllYes B := by
  have h := maxminAdd (fineMax A dummy.1) (fineMax (both A B) dummy)
  have val := matrixValue a cube (fun x w _ => d2Small A B x w)
    (fun _ => ⟨(dummy.1,dummy),trivial⟩) h
  rw [allBoth] at val
  have split : Worst r C (K+2) ↔
      failed (AllYes A)+failed (AllYes A ∧ AllYes B)=1 := by
    constructor
    · intro e
      have := e.unique val
      omega
    intro e
    rw [e] at val
    exact val
  rw [split]
  by_cases fa : AllYes A <;> by_cases fb : AllYes B <;> simp [failed,fa,fb]

#print axioms matrix_dist
#print axioms mixedUpper
#print axioms repeatedLE
#print axioms matrixLE
#print axioms matrixValue
#print axioms metricMaxMin
#print axioms maxminAdd
#print axioms d2Exact
end PuzzleLogic
