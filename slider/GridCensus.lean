-- SPDX-License-Identifier: MIT
import GridFace

/-!
按补全数最优方向。令主分支使用重复码与费用位。每个主分支附加
距其恰一位、费用位相同的副分支，副分支强制方向零。
非码字上总有更近的副分支，故只有码字能给方向一贡献计数。
-/
namespace Grid.Census
open Physical PuzzleLogic SwitchCost
variable {m q n : Nat} {Y : Type}

abbrev width (m q : Nat) := (2*(q+1)+1)*m
abbrev Word (m q : Nat) := Bits (width m q)
abbrev Key (m q : Nat) := Bits (width m q+q)
abbrev Data (m q : Nat) (Y : Type) := Bits m → Bits q → Bool → Y → Prop
abbrev Note (m : Nat) (Y : Type) := Bool × Bits m × Bool × Y
def center (q : Nat) (x : Bits m) := repeatCode x (q+1)
def ticket (w : Word m q) : Key m q := cat w (zeros q)
def cost (u : Bits q) := distance (zeros q) u

def Allows (x : Bits m) (w : Word m q) (b i : Bool) :=
  (w=center q x ∧ i=b) ∨ (distance (center q x) w=1 ∧ i=false)

def Branch (R : Data m q Y) (z : Key m q) (d : Note m Y) :=
  R d.2.1 (tailPart (width m q) q z) d.2.2.1 d.2.2.2 ∧
    Allows d.2.1 (headPart (width m q) q z) d.2.2.1 d.1

structure Decides (R : Data m q Y) (P : Bits m → Prop) : Prop where
  live : ∀ x, ∃ u b y, R x u b y
  right : ∀ x u b y, R x u b y → (∀ v i t, R x v i t → cost u ≤ cost v) → (b=true ↔ P x)

def Reads (q : Nat) (P : Bits m → Prop) (w : Word m q) := ∃ x, w=center q x ∧ P x

variable {R : Data m q Y} {P : Bits m → Prop}

theorem center_one (q : Nat) {x y : Bits m} (e : center q x = center q y) : x=y := by
  have h := congrArg (majorityRead m (q+1)) e
  simpa only [center,majority_repeat] using h

theorem center_far {x y : Bits m} (h : distance (center q x) (center q y) ≤ q+1) : x=y := by
  have e := majority_near x (q+1) (center q y) h
  rw [center,majority_repeat] at e
  exact e.symm

theorem branch (v : Word m q) (u : Bits q) (x : Bits m) (b i : Bool) (y : Y) :
    Branch R (cat v u) (i,x,b,y) ↔ R x u b y ∧ Allows x v b i := by
  simp only [Branch,cat_head,cat_tail]

theorem primary {x : Bits m} {u : Bits q} {b : Bool} {y : Y} (good : R x u b y) :
    Branch R (cat (center q x) u) (b,x,b,y) :=
  (branch _ _ _ _ _ _).mpr ⟨good,.inl ⟨rfl,rfl⟩⟩

theorem possible (h : Decides R P) : Feasible (Branch R) := by
  obtain ⟨u,b,y,yes⟩ := h.live (zeros m)
  exact ⟨_,_,primary yes⟩

theorem exists_best {F : Bits n → Y → Prop} (live : Feasible F) (u : Bits n) :
    ∃ z y, BestSide F u z y := by
  obtain ⟨z,y,ok⟩ := live
  obtain ⟨d,⟨w,t,hit,eq⟩,low⟩ := leastBounded
    (H:=fun d => ∃ w t, F w t ∧ distance u w=d) _ ⟨z,y,ok,rfl⟩
  exact ⟨w,t,hit,fun a b yes => eq ▸ low _ ⟨a,b,yes,rfl⟩⟩

theorem compare_fee (w : Word m q) (v : Word m q) (u : Bits q) :
    distance (ticket w) (cat v u) = distance w v + cost u := distance_cat _ _ _ _

#print axioms center_far
#print axioms possible
#print axioms exists_best

theorem locate (v w : Word m q) (u : Bits q) (x : Bits m) (b i : Bool) (y : Y)
    (best : BestSide (Branch R) (ticket w) (cat v u) (i,x,b,y)) (marked : i=true) :
    w=center q x := by
  obtain ⟨ok,side⟩ := (branch _ _ _ _ _ _).mp best.1
  obtain ⟨rfl,rfl⟩ : v=center q x ∧ i=b := side.resolve_right (fun h => by
    exact Bool.false_ne_true (h.2.symm.trans marked))
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,step,better⟩ := Valley.edit (Ne.symm ne)
  have aux : Branch R (cat z u) (false,x,i,y) :=
    (branch _ _ _ _ _ _).mpr ⟨ok,.inr ⟨step,rfl⟩⟩
  have cmp := best.2 _ _ aux
  rw [compare_fee,compare_fee,Valley.commute w (center q x),Valley.commute w z] at cmp
  omega

theorem centered (h : Decides R P) (v : Word m q) (u : Bits q)
    (x t : Bits m) (b i : Bool) (y : Y)
    (best : BestSide (Branch R) (ticket (center q t)) (cat v u) (i,x,b,y)) :
    i=true ↔ P t := by
  obtain ⟨ok,side⟩ := (branch _ _ _ _ _ _).mp best.1
  have close : distance (center q x) v ≤ 1 := by
    rcases side with ⟨eq,_⟩|⟨eq,_⟩
    · rw [eq,ham_refl];decide
    exact Nat.le_of_eq eq
  obtain ⟨s,j,a,good⟩ := h.live t
  have upper := best.2 _ _ (primary good)
  rw [compare_fee,compare_fee,ham_refl] at upper
  have cap : cost s ≤ q := ham_upper _ _
  have same : x=t := by
    have bound := Valley.triangle (center q x) v (center q t)
    rw [Valley.commute v (center q t)] at bound
    exact center_far (q:=q) (by omega)
  subst t
  have point := best.2 _ _ (primary ok)
  rw [compare_fee,compare_fee,ham_refl] at point
  have eq := ham_zero.mp (show distance (center q x) v=0 by omega)
  subst v
  have label := (side.resolve_right (fun s => by
    have := s.1
    rw [ham_refl] at this
    contradiction)).2
  rw [label]
  apply h.right x u b y ok
  intro d g t valid
  have cmp := best.2 _ _ (primary valid)
  rw [compare_fee,compare_fee,ham_refl] at cmp
  omega

theorem decide_side (h : Decides R P) (w : Word m q) (z : Key m q) (d : Note m Y)
    (best : BestSide (Branch R) (ticket w) z d) : d.1=true ↔ Reads q P w := by
  obtain ⟨i,x,b,y⟩ := d
  obtain ⟨v,u,rfl⟩ : ∃ v : Word m q, ∃ u : Bits q, z=cat v u :=
    ⟨_,_,(cat_both (width m q) q z).symm⟩
  constructor
  · intro mark
    have eq := locate _ _ _ _ _ _ _ best mark
    subst w
    exact ⟨x,rfl,(centered h _ _ x x _ _ _ best).mp mark⟩
  rintro ⟨t,rfl,hit⟩
  exact (centered h _ _ _ t _ _ _ best).mpr hit

#print axioms locate
#print axioms centered
#print axioms decide_side

end Grid.Census
