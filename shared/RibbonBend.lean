-- SPDX-License-Identifier: MIT
-- 交换层外线只有三类直角折线。以下引理同时给出精确支撑集和简单性。
import RibbonPath
set_option maxHeartbeats 700000
namespace RibbonLayout
open TileCharge Path
variable {x z y b t : Int} {p : Path} {u v : Cell} {S : Cell → Prop}

structure Trace (p : Path) (u v : Cell) (S : Cell → Prop) : Prop where
  simple : p.Simple
  start : p.start=u
  finish : p.finish=v
  has : ∀ q, p.Has q ↔ S q

namespace Trace
theorem downTrace (x : Int) (h : y<t) :
    Trace (down x y t) (x,y) (x,t) (fun q => q.1=x ∧ y≤q.2 ∧ q.2≤t) :=
  ⟨down_simple h,down_start _ _ _,down_finish (Int.le_of_lt h),fun _ => down_has (Int.le_of_lt h)⟩
theorem rightTrace (y : Int) (h : x<z) :
    Trace (right y x z) (x,y) (z,y) (fun q => q.2=y ∧ x≤q.1 ∧ q.1≤z) :=
  ⟨right_simple h,right_start _ _ _,right_finish (Int.le_of_lt h),fun _ => right_has (Int.le_of_lt h)⟩
theorem rev (p0 : Trace p u v S) : Trace p.rev v u S :=
  ⟨p0.simple.rev,(rev_start p).trans p0.finish,(rev_finish p).trans p0.start,
    fun q => (rev_has _ _).trans (p0.has q)⟩

theorem join {q : Path} {w : Cell} {T : Cell → Prop}
    (hp : Trace p u v S) (hq : Trace q v w T)
    (only : ∀ z, S z → T z → z=v) : Trace (p.join q) u w (fun z => S z ∨ T z) := by
  have e := hp.finish.trans hq.start.symm
  refine ⟨hp.simple.join hq.simple e ?_,(join_start p q).trans hp.start,
    (join_finish e).trans hq.finish,?_⟩
  · intro z hz gz
    exact (only z ((hp.has z).mp hz) ((hq.has z).mp gz)).trans hp.finish.symm
  intro z
  rw [join_has e,hp.has,hq.has]
end Trace

namespace Bend
def dog (x z y b t : Int) :=
  ((down x y b).join (right b x z)).join (down z b t)
def dogSet (x z y b t : Int) (q : Cell) :=
  (q.1=x ∧ y≤q.2 ∧ q.2≤b) ∨ (q.2=b ∧ x≤q.1 ∧ q.1≤z) ∨ (q.1=z ∧ b≤q.2 ∧ q.2≤t)

theorem dog_ok (hx : x<z) (hy : y<b) (ht : b<t) :
    Trace (dog x z y b t) (x,y) (z,t) (dogSet x z y b t) := by
  have g := (Trace.downTrace x hy).join (Trace.rightTrace b hx)
    (fun _ h k => Prod.ext h.1 k.1)
  have e := g.join (Trace.downTrace z ht) (by
    intro u h k
    rcases h with h|h
    · have := h.1; have := k.1; omega
    exact Prod.ext k.1 h.1)
  exact ⟨e.simple,e.start,e.finish,fun _ => (e.has _).trans or_assoc⟩

def into (x z y b : Int) := (down z y b).join (right b x z).rev
def intoSet (x z y b : Int) (q : Cell) :=
  (q.1=z ∧ y≤q.2 ∧ q.2≤b) ∨ (q.2=b ∧ x≤q.1 ∧ q.1≤z)
theorem into_ok (hx : x<z) (hy : y<b) :
    Trace (into x z y b) (z,y) (x,b) (intoSet x z y b) :=
  (Trace.downTrace z hy).join (Trace.rightTrace b hx).rev
    (fun _ h k => Prod.ext h.1 k.1)

def away (x z b t : Int) := (right b x z).rev.join (down x b t)
def awaySet (x z b t : Int) (q : Cell) :=
  (q.2=b ∧ x≤q.1 ∧ q.1≤z) ∨ (q.1=x ∧ b≤q.2 ∧ q.2≤t)
theorem away_ok (hx : x<z) (ht : b<t) :
    Trace (away x z b t) (z,b) (x,t) (awaySet x z b t) :=
  (Trace.rightTrace b hx).rev.join (Trace.downTrace x ht)
    (fun _ h k => Prod.ext k.1 h.1)
end Bend
end RibbonLayout
#print axioms RibbonLayout.Bend.dog_ok
#print axioms RibbonLayout.Bend.into_ok
#print axioms RibbonLayout.Bend.away_ok
