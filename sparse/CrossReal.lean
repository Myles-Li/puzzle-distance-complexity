-- 跨期表的预算包含真实滑步、变换布局与两端归位。两套线的实际方向可随事件而异。
import sparse.CrossRaw
namespace Rated.Mixed
open RatedLine SharedLine.Spot TimedDrain Freight SlideCore
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse)
open SlideNet (straight)
open ExactShift (cost)
variable {n N H V L j m : Nat} {safe : Cell → Prop} {d X Xh Xv dh dv ext round : Dest}
    {S : Rate} {G : Nat → Stage} {home : Map} {U T F : Nat → Cell}
    {sv sh e : Spec} {A : Board} {p : Cell}

structure Routes (n N H V : Nat) (safe : Cell → Prop) (Xh dh Xv dv : Dest)
    (G : Nat → Stage) (ext round : Dest) (U T : Nat → Cell) where
  times : Schedule n N H V safe (plain Xh) dh (plain Xv) dv G ext
  count : 0<N
  spare : N+3≤n*n
  h : Cross.Raw Xh dh (hRates N G) N H (G 0).h (fun j => U (N-1-j))
  v : Cross.Raw Xv dv (vRates G) N V (G N).v T
  near : ∀ j, j<N → straight N Xh dh Xv dv j ≤ dist (U j) (T j) + round j

def Routes.billing (u : Routes n N H V safe Xh dh Xv dv G ext round U T) :=
  2992*(u.v.fee + 10*total N (cross_v G (plain Xv) dv) +
       (u.h.fee + 10*total N (cross_h N G (plain Xh) dh)) + total N (fun t => (G t).bend)) +
  total N ext

def Routes.overhead (u : Routes n N H V safe Xh dh Xv dv G ext round U T) :=
  total N round + u.billing + u.h.terminal + u.v.terminal + n*(n*n-N) + n*n + n


theorem Routes.trip (t : Routes n N H V safe Xh dh Xv dv G ext round U T)
    (eh : sh.start=Xh) (ev : sv.start=Xv)
    (paidH : total N (fee sh dh N (hRates N G))≤t.h.fee)
    (paidV : total N (fee sv dv N (vRates G))≤t.v.fee) :
    workPrice N G sh dh sv dv ext ≤ total N (straight N Xh dh Xv dv) + t.billing := by
  have ch : cross_h N G sh dh=cross_h N G (plain Xh) dh := by
    funext a;unfold cross_h crossings;rw [eh];rfl
  have cv : cross_v G sv dv=cross_v G (plain Xv) dv := by
    funext a;unfold cross_v crossings;rw [ev];rfl
  have u := trip_estimate N sh dh sv dv G ext
  rw [show vcost N G sv dv = fun t => fee sv dv N (vRates G) t + 10*cross_v G sv dv t by
    funext t;exact fee_v G sv dv t,total_add,total_mul] at u
  rw [show hcost N G sh dh = fun t => fee sh dh N (hRates N G) t + 10*cross_h N G sh dh t by
    funext t;exact fee_h G sh dh t,total_add,total_mul] at u
  rw [ch,cv,eh,ev] at u
  change workPrice N G sh dh sv dv ext ≤ total N (straight N Xh dh Xv dv) +
    2992*(total N (fee sv dv N (vRates G)) + 10*total N (cross_v G (plain Xv) dv) +
      (total N (fee sh dh N (hRates N G)) + 10*total N (cross_h N G (plain Xh) dh)) +
      total N (fun t => (G t).bend)) + total N ext at u
  unfold Routes.billing
  omega

theorem Routes.appointment (t : Routes n N H V safe Xh dh Xv dv G ext round U T)
    (ok : ExactShift.Good n N F) (clear : ¬Covers N F p)
    (sol : Run n A id p ((G 0).blank 0) m) :
    Run n A id p ((G 0).blank 0)
      (md n A p + 9000000*(markCost N A F U T + t.overhead)) := by
  have good := t.times.mode 0 t.count
  obtain ⟨sh,eh,rateH,preFee⟩ := t.h.arrange good.horiz.bounds
  obtain ⟨sv,ev,rateV,postFee⟩ := t.v.arrange good.vert.bounds
  obtain ⟨B,walk⟩ := walk_to sol.src sol.dst (dist_cap sol.src sol.dst) A
  obtain ⟨Z,okZ,avoidZ,matchZ,shift⟩ := track walk ok clear
  have run := solve (t.times.rename eh ev) t.count t.spare okZ avoidZ (walk.reverse.trans sol)
  have charge := t.trip eh ev rateH rateV
  have pre : cost N Z (before N G sh dh) ≤ 2*n + cost N F U + t.h.terminal := by
    have x := cost_tri N Z U (before N G sh dh)
    have y := cost_tri N Z F U
    rw [cost_sym N Z F] at y
    have z : cost N U (before N G sh dh) ≤ t.h.terminal := by
      rw [←cost_reindex N U (before N G sh dh)]
      refine Nat.le_trans (Nat.le_of_eq ?_) preFee
      apply total_change
      intro i hi
      simp only [before,show N-1-(N-1-i)=i by omega]
    omega
  have post : cost N (after N G sv dv) (fun j => B (Z j)) ≤
      t.v.terminal + cost N T (fun j => A (F j)) := by
    have eq : cost N T (fun j => B (Z j)) = cost N T (fun j => A (F j)) := by
      apply total_change
      intro j hj
      dsimp only
      rw [matchZ _ hj]
    have x := cost_tri N (after N G sv dv) T (fun j => B (Z j))
    rw [eq,cost_sym N (after N G sv dv) T] at x
    exact Nat.le_trans x (Nat.add_le_add_right postFee _)
  have path : total N (straight N Xh dh Xv dv) ≤ md n A p + markCost N A F U T + total N round := by
    have x := total_mono N t.near
    rw [total_add] at x
    exact Nat.le_trans x (Nat.add_le_add_right (via_refs ok clear A U T) _)
  refine (walk.trans run).weaken ?_
  unfold Routes.overhead
  unfold markCost at path ⊢
  have nn := Nat.zero_le (n*n)
  have nn' := Nat.zero_le (n*(n*n-N))
  omega


#print axioms Routes.appointment
end Rated.Mixed

