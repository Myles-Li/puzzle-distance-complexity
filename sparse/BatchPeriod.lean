-- 整期供给条件只有严格有向箱段对、各终止箱段的逐小段计数与静态位置。
import sparse.BatchDemand
import models.MedianCost
namespace RatedLine
open TimedDrain Freight SharedGrid
open SharedLine (total total_const total_mono total_change total_mul)
variable {p k J H h D i q a w t u v m r y N L b c cap : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest} {T : Table} {g : System m k L b}

structure SupplyGrid (g : System m k L b) (e : Spec) (d : Dest)
    (N a J w c cap : Nat) : Prop where
  starts : ∀ t, t<m → Forecast (g.line t) e d N a J w c cap
  targets : ∀ j, a≤j → j<a+J*w → ∃ t i, t<m ∧ i<k ∧ d j=(g.line t).dest i

def stocks (m h H J cap : Nat) := m*(cap*stockTime h H J)

theorem SupplyGrid.service (f : SupplyGrid g e d N a J w c cap)
    (r : Sheet e a J w h p T) (tags : ∀ t, t<m → Arranged T (g.line t) h)
    (room : tail h p≤J) (last : J<tail h (p+1))
    (bpos : 0<b) (kh : k≤2^h) (kH : k≤H) (rate : 6*b≤H*c) :
    Served e d N L a (J*w) (stocks m h H J cap) := by
  obtain ⟨v⟩ := dueTable kh kH room last
  let forms := fun z : SlideCore.Cell => bin (g.line z.1) a J w v.left z.2
  let lookup := fun i => forms (square k i)
  refine ⟨m*k,lookup,?_,?_,?_⟩
  · intro j l u
    obtain ⟨t,i,tm,ik,eq⟩ := f.targets j l u
    refine ⟨block k t i,bgrow tm ik,?_⟩
    dsimp only [lookup,forms,square]
    rw [bdiv ik,bmod ik]
    exact (bin_contains v.left).mpr eq
  · intro z hz
    have kp : 0<k := Nat.pos_of_mul_pos_left (show 0<m*k by omega)
    have tm := (Nat.div_lt_iff_lt_mul kp).mpr hz
    exact (f.starts (z/k) tm).done r (tags _ tm) room bpos kh rate v (Nat.mod_lt z kp)
  rw [split_rows m k (fun z => span a (J*w) ((forms z).tax d)),stocks,←total_const m]
  apply total_mono
  intro t tm
  have q := Nat.mul_le_mul_left cap v.totalFee
  rw [←total_mul] at q
  refine Nat.le_trans (total_mono _ ?_) q
  intro i ik
  rw [Nat.mul_comm cap]
  exact bin_total v.left (v.limited _ ik) ((f.starts t tm).ends _ ik)

structure Period (e : Spec) (d : Dest) (N m k L b h H J c cap a w : Nat) where
  grid : System m k L b
  traces : SupplyGrid grid e d N a J w c cap
  levels : Nat
  high : levels≤h
  room : tail h levels≤J
  full : J<tail h (levels+1)
  table : Table
  size : ∀ x, (table x).length≤h+2
  tags : ∀ t, t<m → Arranged table (grid.line t) h
  sheet : Sheet e a J w h levels table

variable {S : Rated.Rate} {recent exc : Dest} {cheap : Nat}

theorem Period.checked (r : Period e d N m k L b h H J c cap a w)
    (bpos : 0<b) (kh : k≤2^h) (kH : k≤H) (rate : 6*b≤H*c)
    (own : ∀ t, a≤t → t<a+J*w → ∀ q, a≤q → q<a+J*w → S t q ≤ recent q)
    (old : ∀ t, a≤t → t<a+J*w → ∀ q, q<a → S t q ≤ cheap+exc q) :
    Check e d S recent exc N L cheap (grades h) (stocks m h H J cap) a (J*w) :=
  ⟨r.sheet.windowGrades r.room r.high r.size,r.sheet.later,own,old,
    r.traces.service r.sheet r.tags r.room r.full bpos kh kH rate⟩

#print axioms SupplyGrid.service
#print axioms Period.checked
end RatedLine
