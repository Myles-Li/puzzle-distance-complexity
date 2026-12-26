-- SPDX-License-Identifier: MIT
import HammingPanel

/-! 最优见证恢复、数值询问一定有结果、不可达输入的特殊返回值，以及对数分支的多项式包络。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {P W : Type} {r : Rules P W} {a b n m L k B : Nat}

namespace Builder
variable (bld : Builder)

def priceProgram (f : Form (Fin a)) (c : Fin m → Form (Fin a))
    (cost : Bits a → Nat) (h : ∃ y, sat f y)
    (ok : ∀ y, sat f y → ∀ i, eval y (c i)=unary m (cost y) i) :
    (bld.output (priceForm f c)).Program (price m (sat f) cost) :=
  bld.realize (Change.same (fun q y => (price_eval _ _ _ ok q y).symm)) (priceFeasible _ _ h)

theorem prices (f : Form (Fin a)) (c : Fin m → Form (Fin a))
    (cost : Bits a → Nat) (h : ∃ y, sat f y)
    (ok : ∀ y, sat f y → ∀ i, eval y (c i)=unary m (cost y) i)
    (small : ∀ y, sat f y → cost y≤m) (v : Nat) :
    let d := bld.output (priceForm f c)
    Exact d.rule (d.board (zeros m)) (d.base+2*v) ↔ Parses (sat f) cost v := by
  let u := bld.priceProgram f c cost h ok
  exact priceValue (u.embed.ordinary (priceFeasible m cost h)) small h v

theorem bestSearch (f : Form (Fin a)) (c : Fin m → Form (Fin a))
    (cost : Bits a → Nat) (h : ∃ y, sat f y)
    (ok : ∀ y, sat f y → ∀ i, eval y (c i)=unary m (cost y) i)
    (small : ∀ y, sat f y → cost y≤m) :
    let d := bld.output (priceForm f c)
    ∀ w, Optimal d.rule (d.board (zeros m)) w →
    let y := ((bld.priceProgram f c cost h ok).decode (zeros m) w).2
    sat f y ∧ w.length=d.base+2*cost y ∧ ∀ z, sat f z → cost y≤cost z := by
  let u := bld.priceProgram f c cost h ok
  exact fun _ opt => (u.ordinary (priceFeasible m cost h)).bestWitness small h opt

theorem singleAnswer (p : Questions (Fin a) Empty n) :
    let d := bld.output (npNet p)
    Exact d.rule (d.board (zeros (maxAnswer n)))
      (d.base+2*(maxAnswer n-rank (honest (npTree p)))) := by
  have v := transcriptMin (npTree p) (zeros a)
  obtain ⟨x,h,_⟩ := v.1
  have g := priceFeasible (maxAnswer n) reversedRank (H:=positive (npTree p)) ⟨x,h⟩
  have e := (bld.realize (npChange p) g).embed.ordinary g
  exact (priceValue e (fun _ _ => Nat.sub_le _ _) ⟨x,h⟩ _).mpr v

theorem worstAnswer (p : Questions (Fin a) (Fin b) n) :
    let d := bld.output (sigmaNet p)
    Worst d.rule (d.items (zeros (maxAnswer n))) (d.base+2*rank (honest (sigmaTree p))) := by
  have t : ∀ _ : Bits (HistSize n a), ∃ _ : Fin n → Bits b, True :=
    fun _ => ⟨fun _ => zeros b,trivial⟩
  have g := matrix_feasible (maxAnswer n) (reward (sigmaTree p)) (H:=free) t
  have e := (bld.realize (sigmaChange p) g).embed
  exact boardMaxMin e (bld.output (sigmaNet p)).gates (fun x y _ => rewardSmall _ x y)
    t (transcriptMaxMin _ (zeros b))

end Builder

def TotalDistance (r : Rules P W) (p : P) : Option Nat → Prop
  | none => ¬Reach r p
  | some d => Exact r p d

def valueOrNone (oracle : Nat → Bool) (L : Nat) : Option Nat × List Nat :=
  if oracle L then
    let z := bisect oracle L
    (some z.1,L::z.2)
  else (none,[L])

theorem totalRead (cap : Cap r L) (p : P) (oracle : Nat → Bool)
    (answers : ∀ k, oracle k=true ↔ Within r p k) :
    TotalDistance r p (valueOrNone oracle L).1 ∧
    (valueOrNone oracle L).2.length≤L.log2+2 := by
  unfold valueOrNone
  split
  · rename_i yes
    obtain ⟨w,h,_⟩ := (answers _).mp yes
    obtain ⟨eq,cost⟩ := readSingle cap ⟨w,h⟩ oracle answers
    exact ⟨eq,Nat.le_of_eq (congrArg Nat.succ cost)⟩
  rename_i no
  exact ⟨fun h => no ((answers _).mpr (cap p h)),by simp⟩

-- 所有指数项来自明确给出的询问深度 n。取 B≥2^n 后下面每项均为无指数的多项式。
def BoundTree (B k : Nat) := B*(k+9)
def BoundTable (B n : Nat) := B*(n*4+4)+1
def BoundNP (B n k : Nat) := BoundTree B k+B*(BoundTable B n+3)+2
def BoundSigma (B n a k : Nat) :=
  1+B*(BoundTree B k+BoundTable B n+1+3)+2+MatrixOverhead (HistSize n a) B

theorem counter_mono (lt : m≤B) (s : Nat) :
    MatrixOverhead s m ≤ MatrixOverhead s B := by
  unfold MatrixOverhead CounterSize Row
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul
  · omega
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  omega

theorem net_widths (n a b : Nat) (limit : 2^n≤B) :
    maxAnswer n ≤ B ∧ InputSize (HistSize n a) (maxAnswer n) ≤ (2*B+1)*(n+a*n)+B ∧
    ExtraSize (HistSize n a) (maxAnswer n) (b*n) ≤ b*n+(B+1)*(2*B+2)*(n+a*n) := by
  have w : maxAnswer n≤B := by unfold maxAnswer; omega
  refine ⟨w,Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) w,?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  unfold Row
  exact Nat.mul_le_mul (by omega) (by omega)

theorem protectedNPSize (p : Questions (Fin a) Empty n) (t : TreeBound k p) (limit : 2^n≤B) :
    (parityForm (npNet p)).size ≤ BoundNP B n k*5 := by
  have w : maxAnswer n≤B := by unfold maxAnswer; omega
  have u : TableSize n≤BoundTable B n :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ limit) _
  apply Nat.le_trans (parity_size _)
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (npNet_size p t)
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ limit)
      (Nat.mul_le_mul w (Nat.add_le_add_right u _))) _

theorem protectedSigmaSize (p : Questions (Fin a) (Fin b) n)
    (t : TreeBound k p) (limit : 2^n≤B) :
    (parityForm (sigmaNet p)).size ≤ BoundSigma B n a k*5 := by
  have w : maxAnswer n≤B := by unfold maxAnswer; omega
  have u : TableSize n≤BoundTable B n :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ limit) _
  have v : TreeSize n k≤BoundTree B k := Nat.mul_le_mul_right _ limit
  apply Nat.le_trans (parity_size _)
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (sigmaNet_size p t)
  have h := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add v u) 1) 3
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul w h) 1) 2)
    (counter_mono w (HistSize n a))

#print axioms Builder.prices
#print axioms Builder.bestSearch
#print axioms Builder.singleAnswer
#print axioms Builder.worstAnswer
#print axioms totalRead
#print axioms net_widths
#print axioms protectedNPSize
#print axioms protectedSigmaSize
end PuzzleLogic
