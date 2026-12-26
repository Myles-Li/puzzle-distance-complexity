-- 仅按名义事件、箱段物理几何及箱段计数给出滑步证书。没有清理窗口或库存假设。
import sparse.BatchSchedule
import sparse.BoardCertified
namespace Rated
open RatedLine TimedDrain SlideCore SharedLine.Spot Freight
open SharedLine (total)
open SlideNet (straight)
variable {n N H V L j : Nat} {safe : Cell → Prop} {d X Xh Xv dh dv ext round : Dest}
    {S : Rate} {G : Nat → Stage} {home : Map} {U T F : Nat → Cell}
    {sv sh e : Spec} {A : Board} {p : Cell}

theorem Bank.rename (b : Bank n N L S safe (plain X) d home) (eq : e.start=X) :
    Bank n N L S safe e d home := by
  cases e with
  | mk start lo hi tags =>
    change start=X at eq;subst start
    exact ⟨b.bounds,b.inside,b.clean,b.inj,b.terminal,b.skip,b.reload⟩

theorem Schedule.rename (w : Schedule n N H V safe (plain Xh) dh (plain Xv) dv G ext)
    (h : sh.start=Xh) (v : sv.start=Xv) :
    Schedule n N H V safe sh dh sv dv G ext := by
  refine ⟨w.size,w.began,?_,w.trans⟩
  intro t ht
  have g := w.mode t ht
  refine ⟨g.horiz.rename h,g.vert.rename v,g.common,g.start,g.stop,?_⟩
  intro a ha
  rw [h,v];exact g.turn _ ha

structure Routes (n N H V : Nat) (safe : Cell → Prop) (Xh dh Xv dv : Dest)
    (G : Nat → Stage) (ext round : Dest) (U T : Nat → Cell) where
  times : Schedule n N H V safe (plain Xh) dh (plain Xv) dv G ext
  count : 0<N
  spare : N+3≤n*n
  h : Raw Xh dh (hRates N G) N H (G 0).h (fun j => U (N-1-j))
  v : Raw Xv dv (vRates G) N V (G N).v T
  near : ∀ j, j<N → straight N Xh dh Xv dv j ≤ dist (U j) (T j) + round j

def Routes.billing (u : Routes n N H V safe Xh dh Xv dv G ext round U T) :=
  2992*(u.v.fee + 10*total N (cross_v G (plain Xv) dv) +
       (u.h.fee + 10*total N (cross_h N G (plain Xh) dh)) + total N (fun t => (G t).bend)) +
  total N ext

def Routes.overhead (u : Routes n N H V safe Xh dh Xv dv G ext round U T) :=
  total N round + u.billing + u.h.terminal + u.v.terminal + n*(n*n-N) + n*n + n

theorem Routes.attach (u : Routes n N H V safe Xh dh Xv dv G ext round U T) :
    ∃ sh sv, ∃ t : Blueprint n N H V safe sh dh sv dv G ext round U T, t.overhead=u.overhead := by
  obtain ⟨sh,eh,h,h1,h2⟩ := assemble u.h
  obtain ⟨sv,ev,v,v1,v2⟩ := assemble u.v
  have near : ∀ j, j<N → straight N sh dh sv dv j ≤ dist (U j) (T j) + round j := by
    rw [eh,ev];exact u.near
  let t : Blueprint n N H V safe sh dh sv dv G ext round U T :=
    ⟨u.times.rename eh ev,u.count,u.spare,h,v,near⟩
  refine ⟨sh,sv,t,?_⟩
  have ch : cross_h N G sh dh=cross_h N G (plain Xh) dh := by
    funext a;unfold cross_h crossings;rw [eh];rfl
  have cv : cross_v G sv dv=cross_v G (plain Xv) dv := by
    funext a;unfold cross_v crossings;rw [ev];rfl
  simp only [t,Blueprint.overhead,Blueprint.billing,h1,h2,v1,v2,ch,cv]
  rfl

theorem Routes.cert (u : Routes n N H V safe Xh dh Xv dv G ext round U T)
    (cornered : (G 0).blank 0=corner n)
    (src : ExactShift.Good n N F)
    (clear : ∀ j, j<N → A (F j)≠corner n)
    (cost : markCost N A F U T + u.overhead ≤ j) :
    SampleFlux.Certified n A j := by
  obtain ⟨sh,sv,t,eq⟩ := u.attach
  exact .via t cornered src clear (eq.symm ▸ cost)

theorem Routes.run (u : Routes n N H V safe Xh dh Xv dv G ext round U T)
    (cornered : (G 0).blank 0=corner n) (src : ExactShift.Good n N F)
    (clear : ∀ j, j<N → A (F j)≠corner n) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+9000000*(markCost N A F U T + u.overhead)) := by
  rw [←SampleFlux.legal_md sol]
  exact (u.cert cornered src clear (Nat.le_refl _)).solve sol

#print axioms Routes.cert
#print axioms Routes.run
end Rated
