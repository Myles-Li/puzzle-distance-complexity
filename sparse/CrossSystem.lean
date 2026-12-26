-- 对所有线路共用一张登记表。只检验同一组直线上的带宽、供给和到货上限。
import sparse.CrossSegments
import sparse.BatchSchedule
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total total_reverse gap late transpose)
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d X : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest} {g : System m k L b}


structure Supply (s : Strip k L b) (X d tick : Dest) (N J p c cap : Nat) : Prop where
  sep : Barrier X d N s.left
  entry : ∀ i, i<N → s.first≤d i → s.first≤X i
  first : ∀ j, j<N → Region s 0 (d j) → d j=s.first
  last : ∀ j, j<N → Region s (k-1) (d j) → d j=s.dest (k-1)
  service : Enough s (plain X) d tick p J c
  arrivals : ∀ i, i<k → ∀ t, t<p*J → span (tick t) (tick (t+1)-tick t) (targets s d i)≤cap

structure Grid (g : System m k L b) (X d tick : Dest) (N J p c cap : Nat) : Prop where
  supply : ∀ l, l<m → Supply (g.line l) X d tick N J p c cap
  covers : ∀ j, j<N → ∃ l, l<m ∧ ∃ i, Region (g.line l) i (d j)

theorem Supply.report (f : Supply s X d tick N J p c cap) (dense : Dense T s h)
    (large : h+1≤J) (asc : Asc tick) :
    Report s (program X tick T h J) d tick T N h J p c cap :=
  ⟨f.sep,f.entry,f.first,f.last,f.service,f.arrivals,dense,fun _ qh => signup_all large asc qh p⟩

theorem covered {t : Nat} (f : Grid g X d tick N J p c cap) (tn : t≤N) :
    inventory e d t ≤ total m (fun l => mass (g.line l) e d t) := by
  let score := fun l j => total k (fun i => pending (g.line l) e d t i j)
  have bill : total m (fun l => mass (g.line l) e d t) =
      total t (fun j => total m (fun l => score l j)) := by
    rw [transpose t]
    apply total_change
    intro l _
    exact transpose _ _ _
  rw [bill]
  apply total_mono
  intro j jt
  obtain ⟨l,lm,i,ik,inside⟩ := f.covers _ (Nat.lt_of_lt_of_le jt tn)
  have hi := Freight.value_below (F:=fun l => score l j) l lm
  have lo := Freight.value_below (F:=fun i => pending (g.line l) e d t i j) i ik
  change pending (g.line l) e d t i j ≤ score l j at lo
  rw [pending,if_pos inside] at lo
  exact Nat.le_trans lo hi

def stocks (m k b cap h H : Nat) := m*perLine k b cap h H

theorem global_inventory (f : Grid g X d tick N J p c cap)
    (dense : ∀ l, l<m → Dense T (g.line l) h)
    (size : Sizes k L b h H J c) (asc : Asc tick) (zero : tick 0=0) (endT : tick (p*J)=N)
    (kp : 0<k) (ok : Intervals (plain X) d N L) (rp : r≤p) :
    inventory (program X tick T h J) d (tick (r*J)) ≤ stocks m k b cap h H := by
  let e := program X tick T h J
  have tn := asc _ _ (Nat.mul_le_mul_right J rp)
  rw [endT] at tn
  refine Nat.le_trans (covered f tn) ?_
  rw [stocks,←total_const m (perLine k b cap h H)]
  apply total_mono
  intro l lm
  have log := ((f.supply l lm).report (dense l lm) size.large asc).partial rp
  exact line_bound (e:=e) (fun j hj => ok _ hj) size log asc zero tn kp

#print axioms global_inventory
end RatedLine.Cross

