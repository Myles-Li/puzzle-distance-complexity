-- 每层正超额的加权距离。预留连圈项可作为普通的单元素组，两端自动相接。
import sparse.MatchPair
namespace MultiMatch
open SharedLine Freight
variable {M k i j z m x : Nat} {a b : Perm M} {T U : Tree M k}

structure Grid (T : Tree M k) where
  keys : Nat → Nat
  range : ∀ i, i≤k → Labels T i (keys i)
  slots : ∀ i, i≤k → ∀ y, y<M → T.seat i y<keys i
  span : Nat → Nat

def Grid.budget (g : Grid T) := total (k+1) (fun i => g.span i * fees T i (g.keys i))
def Grid.width (g : Grid T) := total (k+1) g.span

def tax (g : Grid T) (x y : Nat) :=
  total (k+1) (fun i => g.span i * (if T.label i x=T.seat i y then 0 else 1))

theorem total_tax (g : Grid T) (a : Perm M) :
    total M (fun x => tax g x (a x)) =
      total (k+1) (fun i => g.span i * total M (miss T a i)) := by
  change total M (fun x => total (k+1) (fun i => g.span i * miss T a i x)) = _
  rw [transpose M (k+1) (fun x i => g.span i * miss T a i x)]
  apply total_change
  intro i _
  rw [total_mul]

theorem Paired.primary (r : Paired T U a b) (g : Grid T) :
    total M (fun x => tax g x (a x)) = g.budget := by
  rw [total_tax]
  apply total_change
  intro i hi
  dsimp only
  rw [r.fee1 _ (by omega) _ (g.range i (by omega))]

theorem Paired.secondary (r : Paired T U a b) (g : Grid T) (u : Grid U) :
    total M (fun x => tax u x (b x)) ≤
      u.budget + 2*fees T 0 (g.keys 0)*u.width := by
  rw [total_tax,Grid.budget,Grid.width,←total_mul,←total_add]
  apply total_mono
  intro i hi
  have q := r.fee2 _ (show i≤k by omega) _ (u.range i (by omega)) (u.slots i (by omega))
  rw [r.fee1 _ (Nat.zero_le _) _ (g.range _ (Nat.zero_le _))] at q
  have z := Nat.mul_le_mul_left (u.span i) q
  rw [Nat.mul_add,Nat.mul_comm (u.span i) (2*_)] at z
  exact z

def Fits (g : Grid T) (distance : Nat → Nat → Nat) (base toll : Nat → Nat) :=
  ∀ x y, x<M → y<M → distance x y ≤ base x + toll y + tax g x y

theorem Fits.cost {g : Grid T} {distance : Nat → Nat → Nat} {base toll : Nat → Nat}
    (h : Fits g distance base toll) (a : Perm M) :
    total M (fun x => distance x (a x)) ≤
      total M base + total M toll + total M (fun x => tax g x (a x)) := by
  have p := total_mono M (fun x hx => h x (a x) hx (a.valid x hx))
  rw [total_add,total_add,a.total_eq toll] at p
  exact p

theorem Paired.price (r : Paired T U a b) (g : Grid T) (u : Grid U)
    {prefixDist suffixDist : Nat → Nat → Nat} {pre post init final : Nat → Nat}
    (outgoing : Fits g prefixDist pre init) (incoming : Fits u suffixDist post final) :
    total M (fun x => prefixDist x (a x) + suffixDist x (b x)) ≤
      total M pre + total M init + g.budget +
      (total M post + total M final + u.budget + 2*fees T 0 (g.keys 0)*u.width) := by
  rw [total_add]
  apply Nat.add_le_add
  · rw [←r.primary g]
    exact outgoing.cost a
  rw [Nat.add_assoc _ u.budget]
  exact Nat.le_trans (incoming.cost b) (Nat.add_le_add_left (r.secondary g u) _)

#print axioms Paired.price
end MultiMatch
