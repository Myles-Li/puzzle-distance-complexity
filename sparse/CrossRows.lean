-- 时段入口的库存与费用独立于过去的时段数。终态异期错位按相邻期界求和。
import sparse.CrossSystem
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total total_reverse gap late transpose)
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d X : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest} {g : System m k L b}
variable {cheap : Nat} {S : Rated.Rate} {recent exc stamp : Dest}


structure Rows (g : System m k L b) (X d tick stamp recent exc : Dest)
    (S : Rated.Rate) (N p h H J c cap cheap : Nat) : Prop where
  size : Sizes k L b h H J c
  kp : 0<k
  asc : Asc tick
  zero : tick 0=0
  last : tick (p*J)=N
  grid : Grid g X d tick N J p c cap
  same : ∀ t, t<p → ∀ j, tick (t*J)≤j → j<tick ((t+1)*J) →
    ∀ q, tick (t*J)≤q → q<tick ((t+1)*J) → stamp j=stamp q
  own : ∀ t, t<p → ∀ j, tick (t*J)≤j → j<tick ((t+1)*J) →
    ∀ q, tick (t*J)≤q → q<tick ((t+1)*J) → S j q≤recent q
  other : ∀ t, t<p → ∀ j, tick (t*J)≤j → j<tick ((t+1)*J) →
    ∀ q, q<tick (t*J) → S j q≤cheap+exc q

theorem accumulated
    (row : Rows g X d tick stamp recent exc S N p h H J c cap cheap)
    (dense : ∀ l, l<m → Dense T (g.line l) h) (lengths : ∀ i,(T i).length≤2*h+3)
    (ok : Intervals (plain X) d N L) :
    let e := program X tick T h J
    let stock := stocks m k b cap h H
    Calendar e d S recent exc cheap (windows h) stock N p ∧
    total N (misplaced e d stamp N) ≤ p*(2*(L+stock)) := by
  intro e stock
  have guard : Intervals e d N L := fun j hj => ok j hj
  have limit : ∀ r, r≤p → inventory e d (tick (r*J)) ≤ stock :=
    fun _ rp => global_inventory row.grid dense row.size row.asc row.zero row.last row.kp ok rp
  suffices ∀ t, t≤p →
      Calendar e d S recent exc cheap (windows h) stock (tick (t*J)) t ∧
      total (tick (t*J)) (misplaced e d stamp N) ≤ t*(2*(L+stock)) by
    have u := this p (Nat.le_refl _)
    rw [row.last] at u
    exact u
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.zero_mul,row.zero]
    exact ⟨.nil,Nat.zero_le _⟩
  | succ t ih =>
    intro tp
    let a := tick (t*J)
    let b := tick ((t+1)*J)-a
    have eq : a+b=tick ((t+1)*J) :=
      Nat.add_sub_of_le (row.asc _ _ (Nat.mul_le_mul_right J (Nat.le_succ _)))
    have ab : a+b≤N := by
      rw [eq,←row.last]
      exact row.asc _ _ (Nat.mul_le_mul_right _ tp)
    obtain ⟨prev,before⟩ := ih (by omega)
    have ep : Season e d S recent exc cheap (windows h) a b := by
      refine ⟨⟨_,Nat.le_refl _,window_bound row.size.large row.asc lengths _⟩,?_,?_⟩
      · rw [eq];exact row.own t tp
      · rw [eq];exact row.other t tp
    have same : SameStamp stamp a b := by rw [SameStamp,eq];exact row.same t tp
    have paid := moving_fee guard ab same
    have initial : inventory e d a ≤ stock := limit t (by omega)
    have finish : inventory e d (a+b) ≤ stock := by rw [eq];exact limit _ tp
    rw [←eq]
    refine ⟨.next prev ep initial,?_⟩
    have cap : span a b (misplaced e d stamp N) ≤ 2*(L+stock) := by omega
    rw [prefix_total,Nat.succ_mul]
    exact Nat.add_le_add before cap

theorem complete
    (row : Rows g X d tick stamp recent exc S N p h H J c cap cheap)
    (ok : Intervals (plain X) d N L) :
    ∃ e : Spec, e.start=X ∧
      total N (fee e d N S) ≤ credit N p cheap (windows h) (stocks m k b cap h H) recent exc ∧
      total N (misplaced e d stamp N) ≤ p*(2*(L+stocks m k b cap h H)) := by
  obtain ⟨T,lengths,dense⟩ := dense_table g h
  obtain ⟨cal,bound⟩ := accumulated row dense lengths ok
  exact ⟨program X tick T h J,rfl,calendar_total (fun _ hj => (ok _ hj).2.1) cal,bound⟩

#print axioms complete
end RatedLine.Cross

