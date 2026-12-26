-- 把匹配中的每个实标签绑定到原盘的一枚数字，沿排程序保留端点费用。
import sparse.MatchCount
import sparse.BatchFinal
namespace MultiMatch
open SharedLine Freight SlideCore
variable {n k K N M : Nat} {T U : Tree (n*n) k} {A : Board} {g : Stops T U K}
    {a b : Perm (n*n)}

structure Location (g : Stops T U K) (A : Board) (N : Nat) where
  fromHome : Nat → Cell
  toHome : Nat → Cell
  out : Grid T
  into : Grid U
  pre : Nat → Nat
  post : Nat → Nat
  init : Nat → Nat
  final : Nat → Nat
  length : N≤n*n
  omit : ∀ x, x<n*n → A (square n x)=corner n → T.pin x=true ∧
    ∀ i j, i<N → j<n*n → g.time j=g.time i → T.label k x≠T.seat k j
  work1 : Fits out (fun x y => dist (square n x) (fromHome y)) pre init
  work2 : Fits into (fun x y => dist (toHome y) (A (square n x))) post final

def Location.fee (u : Location g A N) :=
  total (n*n) u.pre + total (n*n) u.init + u.out.budget +
  (total (n*n) u.post + total (n*n) u.final + u.into.budget +
    2*fees T 0 (u.out.keys 0)*u.into.width)

def loadPoint (q : Manifest g a b) (j : Nat) := square n (q.cargo j)
def leftRef (u : Location g A N) (q : Manifest g a b) (j : Nat) := u.fromHome (q.starts j)
def rightRef (u : Location g A N) (q : Manifest g a b) (j : Nat) := u.toHome (q.ends j)

theorem Manifest.shipments (q : Manifest g a b) (u : Location g A N) (p : Paired T U a b) :
    ExactShift.Good n N (loadPoint q) ∧
    (∀ j, j<N → A (loadPoint q j)≠corner n) ∧
    Rated.markCost N A (loadPoint q) (leftRef u q) (rightRef u q) ≤ u.fee := by
  have small (j) (hj : j<N) := Nat.lt_of_lt_of_le hj u.length
  refine ⟨⟨fun j hj => square_inside (q.cargo.valid _ (small _ hj)),?_⟩,?_,?_⟩
  · intro i j hi hj eq
    exact q.cargo.sep i j (small _ hi) (small _ hj) (square_sep n _ _
      (q.cargo.valid _ (small _ hi)) (q.cargo.valid _ (small _ hj)) eq)
  · intro j hj hit
    have jm := small _ hj
    have fresh := q.cargo.valid _ jm
    obtain ⟨pin,no⟩ := u.omit _ fresh hit
    apply no j (q.starts j) hj (q.starts.valid _ jm) (q.routed j jm).1
    rw [q.load _ jm]
    exact p.first.hold _ fresh pin
  rw [Rated.markCost,ExactShift.cost,ExactShift.cost,←total_add]
  exact q.shipped p u.out u.into u.length u.work1 u.work2

theorem Manifest.cert {H V : Nat} {safe : Cell → Prop}
    {Xh dh Xv dv ext round : TimedDrain.Dest} {G : Nat → Rated.Stage}
    (q : Manifest g a b) (u : Location g A N) (p : Paired T U a b)
    (t : Rated.Routes n N H V safe Xh dh Xv dv G ext round (leftRef u q) (rightRef u q))
    (start : (G 0).blank 0=corner n) :
    SampleFlux.Certified n A (u.fee+t.overhead) := by
  obtain ⟨good,clear,paid⟩ := q.shipments u p
  exact t.cert start good clear (Nat.add_le_add_right paid _)

theorem Manifest.run {H V : Nat} {safe : Cell → Prop}
    {Xh dh Xv dv ext round : TimedDrain.Dest} {G : Nat → Rated.Stage}
    (q : Manifest g a b) (u : Location g A N) (p : Paired T U a b)
    (t : Rated.Routes n N H V safe Xh dh Xv dv G ext round (leftRef u q) (rightRef u q))
    (start : (G 0).blank 0=corner n) {y : Cell} (sol : SlideCore.Solvable n A y) :
    Run n A id y (corner n) (md n A y + 9000000*(u.fee+t.overhead)) := by
  rw [←SampleFlux.legal_md sol]
  exact (q.cert u p t start).solve sol

#print axioms Manifest.cert
#print axioms Manifest.run
end MultiMatch
