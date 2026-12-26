-- 每期由一个起始空闲段和 h+1 个服务段组成。把同一标记在本期内连成整块计费。
import sparse.CrossProgram
import sparse.CrossLedger
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total total_reverse gap late transpose)
variable {h J q H D r p a i t j c b k L N cap m : Nat} {e : Spec} {d X : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest} {g : System m k L b}


def windows (h : Nat) := (h+2)*(2*h+5)

theorem interval_sum {x y z : Nat} (u : x≤y) (v : y≤z) : y-x+(z-y)=z-x := by omega

theorem piecewise (large : h+1≤J) (asc : Asc tick) (lengths : ∀ i,(T i).length≤2*h+3)
    (p : Nat) (t : Nat) (le : t≤h+1) :
    Segments (program X tick T h J) (tick (p*J))
      (pulse tick h J p (h+1-t)-tick (p*J)) ((t+1)*(2*h+5)) := by
  have bill : ∀ i,2+(T i).length≤2*h+5 := fun i => by have := lengths i;omega
  have low : ∀ q, tick (p*J)≤pulse tick h J p q :=
    fun q => asc _ _ (Nat.le_add_right _ _)
  induction t with
  | zero =>
    have win : Window (program X tick T h J) 0 0 (tick (p*J)+0)
        (pulse tick h J p (h+1)-tick (p*J)) T := by
      intro j l r
      rw [Nat.add_zero,Nat.add_sub_of_le (low _)] at r
      exact ⟨rfl,absent large asc l r,rfl⟩
    simpa only [Nat.zero_add,Nat.one_mul,Nat.sub_zero] using
      Segments.next (.nil (tick (p*J))) win bill
  | succ t ih =>
    let q := h-t
    have qh : q≤h := Nat.sub_le _ _
    have step : pulse tick h J p (q+1)≤pulse tick h J p q :=
      pulse_le large asc p (Nat.le_succ q) (by omega)
    have prev := ih (by omega)
    rw [show h+1-t=q+1 by omega] at prev
    have win : Window (program X tick T h J) 0 (beginAt tick h J p q)
        (tick (p*J)+(pulse tick h J p (q+1)-tick (p*J)))
        (pulse tick h J p q-pulse tick h J p (q+1)) T := by
      rw [Nat.add_sub_of_le (low _)]
      intro j l r
      rw [Nat.add_sub_of_le step] at r
      exact ⟨rfl,record large asc (show zone tick h J j (p,q) from ⟨qh,l,r⟩),rfl⟩
    have ok := Segments.next prev win bill
    have start := low (q+1)
    rw [show h+1-t.succ=q by omega, Nat.succ_mul]
    rw [show pulse tick h J p (q+1)-tick (p*J)+(pulse tick h J p q-pulse tick h J p (q+1))
      =pulse tick h J p q-tick (p*J) from interval_sum start step] at ok
    exact ok

theorem window_bound (large : h+1≤J) (asc : Asc tick) (lengths : ∀ i,(T i).length≤2*h+3)
    (p : Nat) :
    Segments (program X tick T h J) (tick (p*J))
      (tick ((p+1)*J)-tick (p*J)) (windows h) := by
  have a := piecewise (X:=X) large asc lengths p (h+1) (Nat.le_refl _)
  rw [Nat.sub_self,pulse] at a
  rw [Nat.succ_mul]
  exact a

#print axioms window_bound
end RatedLine.Cross

