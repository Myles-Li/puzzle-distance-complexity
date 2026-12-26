-- SPDX-License-Identifier: MIT
import HammingWords

/-! §7.1 的单盘阈值、给定合法解的最优性、DP 精确值及任意有界最小化。 -/
namespace PuzzleLogic
open SwitchCost

variable {P W Y Z : Type} {r : Rules P W} {K : Nat}

def single (F : Y → Prop) (q : Bits 1) (y : Y) := q 0=true ∨ F y
def zero1 := bit false
def one1 := bit true

variable {F : Y → Prop} {G : Z → Prop} {b : Bits 1 → P}

/-- 可直接构造的已给解。 -/
theorem oneWalk (a : Embed r (single F) K b) (dummy : Y) :
    ∃ w, r.valid (b zero1) w ∧ r.size w=K+2 := by
  obtain ⟨w,v,e⟩ := a.make zero1 one1 dummy (Or.inl rfl)
  exact ⟨w,v,e⟩

theorem oneThreshold (a : Embed r (single F) K b) (dummy : Y) :
    Within r (b zero1) K ↔ ∃ y, F y := by
  have h : Feasible (single F) := ⟨one1,dummy,Or.inl rfl⟩
  rw [a.atBase h]
  simp [single,zero1,bit]

theorem oneExact (a : Embed r (single F) K b) (dummy : Y) :
    (Exact r (b zero1) K ↔ ∃ y, F y) ∧
    (Exact r (b zero1) (K+2) ↔ ¬∃ y, F y) := by
  have h : Feasible (single F) := ⟨one1,dummy,Or.inl rfl⟩
  have t := oneThreshold a dummy
  have small : ∀ w, r.valid (b zero1) w → K ≤ r.size w := by
    intro w v
    obtain ⟨q,y,_,d⟩ := a.extract h v
    omega
  refine ⟨⟨fun g => t.mp g.1,fun e => ⟨t.mpr e,small⟩⟩,?_⟩
  constructor
  · intro g sat
    have := g.threshold.mp (t.mpr sat)
    omega
  · intro unsat
    obtain ⟨w,v,e⟩ := oneWalk a dummy
    refine ⟨⟨w,v,Nat.le_of_eq e⟩,?_⟩
    intro u ok
    obtain ⟨q,y,u',d⟩ := a.extract h ok
    have nq : zero1 0 ≠ q 0 := by
      rcases u' with e' | f
      · simp [zero1,bit,e']
      exact False.elim (unsat ⟨y,f⟩)
    have := ham_at zero1 q nq
    omega

/-- 同一份盘承诺长度只可能是 L 或 L−2。 -/
theorem oneOptimal (a : Embed r (single F) K b) (dummy : Y) {w : W}
    (v : r.valid (b zero1) w) (eq : r.size w=K+2) :
    (Optimal r (b zero1) w ↔ ¬∃ y, F y) ∧
    ((∃ u, r.valid (b zero1) u ∧ r.size u < r.size w) ↔ ∃ y, F y) ∧
    (Exact r (b zero1) (r.size w-2) ∨ Exact r (b zero1) (r.size w)) := by
  obtain ⟨yes,no⟩ := oneExact a dummy
  have opt : Optimal r (b zero1) w ↔ ¬∃ y, F y := by
    simp only [Optimal,eq,v,true_and]
    exact no
  refine ⟨opt,?_,?_⟩
  · have h := Optimal.complement (r:=r) (p:=b zero1) (w:=w)
    rw [opt] at h
    simpa [v] using h.symm
  rw [eq,show K+2-2=K by omega]
  exact Or.imp yes.mpr no.mpr (Classical.em _)

theorem Engine.provided (a : Engine r (single F) K b) (dummy : Y) :
    let w := a.encode zero1 one1 dummy
    r.valid (b zero1) w ∧ r.size w=K+2 ∧
    (Optimal r (b zero1) w ↔ ¬∃ y, F y) := by
  dsimp only
  obtain ⟨v,e⟩ := a.legal zero1 one1 dummy (Or.inl rfl)
  have eq : r.size (a.encode zero1 one1 dummy)=K+2 := e
  exact ⟨v,eq,(oneOptimal a.embed dummy v eq).1⟩

-- 两位分别控制 F 和 F∧G 成功时可取零。
def double (F : Y → Prop) (G : Z → Prop) (q : Bits 2) (w : Y × Z) :=
  (q 0=true ∨ F w.1) ∧ (q 1=true ∨ (F w.1 ∧ G w.2))

def zero2 : Bits 2 := zeros 2
def one2 : Bits 2 := ones 2
def mid2 : Bits 2 := fun i => decide (i.val=1)

theorem twoCost (q : Bits 2) :
    distance zero2 q = (q 0).toNat + (q 1).toNat := by
  change (false != q 0).toNat + ((false != q 1).toNat + 0) = _
  simp

theorem twoDP {d : Bits 2 → P} (a : Embed r (double F G) K d) (dummy : Y × Z) :
    Exact r (d zero2) (K+2) ↔ (∃ y, F y) ∧ ¬ ∃ z, G z := by
  have h : Feasible (double F G) := ⟨one2,dummy,Or.inl rfl,Or.inl rfl⟩
  change Exact r (d zero2) (K+2*1) ↔ _
  rw [a.exact h]
  constructor
  · rintro ⟨⟨q,⟨y,z⟩,⟨p,t⟩,e⟩,lo⟩
    have fy : F y := by
      rcases p with p | p
      · rcases t with t | t
        · rw [twoCost,p,t] at e
          contradiction
        exact t.1
      exact p
    refine ⟨⟨y,fy⟩,?_⟩
    rintro ⟨z',gz⟩
    have bad := lo zero2 (y,z') ⟨Or.inr fy,Or.inr ⟨fy,gz⟩⟩
    rw [ham_refl] at bad
    omega
  rintro ⟨⟨y,fy⟩,ng⟩
  refine ⟨⟨mid2,(y,dummy.2),⟨Or.inr fy,Or.inl rfl⟩,rfl⟩,?_⟩
  rintro q ⟨_,z⟩ ⟨_,a⟩
  rcases a with t | t
  · rw [twoCost,t]
    exact Nat.le_add_left _ _
  exact False.elim (ng ⟨z,t.2⟩)

-- 一元费用的度量归约及最优路输出。
variable {m : Nat} {H : Y → Prop} {cost : Y → Nat} {u : Bits m → P}

def price (m : Nat) (H : Y → Prop) (cost : Y → Nat) (q : Bits m) (y : Y) :=
  H y ∧ q=unary m (cost y)

theorem priceFeasible (m : Nat) (cost : Y → Nat) (h : ∃ y, H y) :
    Feasible (price m H cost) := by
  obtain ⟨y,v⟩ := h
  exact ⟨_,y,v,rfl⟩

theorem priceValue (a : Embed r (price m H cost) K u) (small : ∀ y, H y → cost y ≤ m)
    (h : ∃ y, H y) (v : Nat) :
    Exact r (u (zeros m)) (K+2*v) ↔ Parses H cost v := by
  rw [a.exact (priceFeasible m cost h)]
  constructor
  · rintro ⟨⟨q,y,⟨ok,e⟩,d⟩,lo⟩
    subst q
    rw [ham_unary (small _ ok)] at d
    refine ⟨⟨y,ok,d⟩,?_⟩
    intro y' t
    have := lo _ y' ⟨t,rfl⟩
    rwa [ham_unary (small _ t)] at this
  rintro ⟨⟨y,ok,e⟩,lo⟩
  refine ⟨⟨_,y,⟨ok,rfl⟩,by rw [ham_unary (small _ ok),e]⟩,?_⟩
  rintro q y' ⟨s,rfl⟩
  rw [ham_unary (small _ s)]
  exact lo _ s

theorem Engine.bestWitness (a : Engine r (price m H cost) K u)
    (small : ∀ y, H y → cost y ≤ m) (h : ∃ y, H y)
    {w : W} (e : Optimal r (u (zeros m)) w) :
    let y := (a.decode (zeros m) w).2
    H y ∧ r.size w=K+2*cost y ∧ ∀ z, H z → cost y ≤ cost z := by
  dsimp only
  obtain ⟨⟨ok,q⟩,eq,lo⟩ := a.decodeOptimal (priceFeasible m cost h) e
  rw [q,ham_unary (small _ ok)] at eq lo
  refine ⟨ok,eq,?_⟩
  intro z v
  have := lo _ z ⟨v,rfl⟩
  rwa [ham_unary (small _ v)] at this

def unprice (K d : Nat) := (d-K)/2

theorem unprice_exact (K v : Nat) : unprice K (K+2*v)=v := by
  unfold unprice
  omega

theorem metricMin (a : Embed r (price m H cost) K u) (small : ∀ y, H y → cost y ≤ m)
    (h : ∃ y, H y) {v d : Nat} (best : Parses H cost v)
    (value : Exact r (u (zeros m)) d) : unprice K d=v := by
  rw [value.unique ((priceValue a small h v).mpr best)]
  exact unprice_exact _ _

#print axioms oneThreshold
#print axioms oneExact
#print axioms oneOptimal
#print axioms Engine.provided
#print axioms twoDP
#print axioms priceValue
#print axioms Engine.bestWitness
#print axioms metricMin
end PuzzleLogic
