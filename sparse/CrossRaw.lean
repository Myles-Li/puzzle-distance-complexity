-- 原始事件与静态几何检验直接产生已付费的全局登记表，给出终态距离预算。
import sparse.CrossRows
import sparse.BatchFinal
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total total_reverse gap late transpose)
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d X : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest} {g : System m k L b}
variable {cheap : Nat} {S : Rated.Rate} {recent exc stamp : Dest}

open SlideCore
open SharedLine.Spot
open SharedLine (Banded total_add total_mul)
variable {home : Rated.Map} {ref : Nat → Cell}

structure Raw (X d : Dest) (S : Rated.Rate) (N L : Nat)
    (home : Rated.Map) (ref : Nat → Cell) where
  recent : Dest
  exc : Dest
  cheap : Nat
  stamp : Dest
  m : Nat
  k : Nat
  b : Nat
  h : Nat
  H : Nat
  J : Nat
  c : Nat
  cap : Nat
  periods : Nat
  tick : Dest
  grid : System m k L b
  rows : Rows grid X d tick stamp recent exc S N periods h H J c cap cheap
  width : Nat
  base : Dest
  tax : Dest
  across : Nat
  bands : Banded X d N L width
  costs : ∀ j, j<N → ∀ x, Compatible (plain X) d N L j x →
    dist (ref j) (home x) ≤ base j + slotTax tax x + 2*RatedLine.offset d j x +
      across*otherTime stamp j x

def Raw.inventory (p : Raw X d S N L home ref) := stocks p.m p.k p.b p.cap p.h p.H
def Raw.fee (p : Raw X d S N L home ref) :=
  credit N p.periods p.cheap (windows p.h) p.inventory p.recent p.exc
def Raw.terminal (p : Raw X d S N L home ref) :=
  total N p.base + total N p.tax + 4*(L*p.width) +
    p.across*(p.periods*(2*(L+p.inventory)))

theorem Raw.arrange (p : Raw X d S N L home ref) (valid : Intervals (plain X) d N L) :
    ∃ e : Spec, e.start=X ∧
      total N (RatedLine.fee e d N S) ≤ p.fee ∧
      ExactShift.cost N ref (fun j => home (pos e d N (slot j))) ≤ p.terminal := by
  obtain ⟨e,eq,paid,count⟩ := complete p.rows valid
  refine ⟨e,eq,paid,?_⟩
  cases e with
  | mk start lo hi tags =>
    change start=X at eq
    subst start
    let e : Spec := ⟨X,lo,hi,tags⟩
    have ok : Intervals e d N L := fun j hj => valid _ hj
    have valid' : ∀ j, j<N → Compatible (plain X) d N L j (pos e d N (slot j)) := by
      intro j hj
      have q := placed ok hj
      exact ⟨q.1,q.2.1,q.2.2⟩
    have work := total_mono N (fun j hj => p.costs _ hj _ (valid' j hj))
    rw [total_add,total_add,total_add,total_mul,total_mul] at work
    have t := slotTax_sum ok p.tax
    have a := Nat.mul_le_mul_left p.across count
    have u : total N (fun j => RatedLine.offset d j (pos e d N (slot j))) ≤ 2*(L*p.width) :=
      banded_error ok p.bands
    change p.across*total N (fun j => otherTime p.stamp j (pos e d N (slot j))) ≤
      p.across*(p.periods*(2*(L+p.inventory))) at a
    refine Nat.le_trans work ?_
    change total N p.base + _ + _ + _ ≤ _
    unfold Raw.terminal
    omega

#print axioms Raw.arrange
end RatedLine.Cross

