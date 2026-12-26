-- SPDX-License-Identifier: MIT
import LoopChoiceData

/-!
在模 n 的实盘上标记某一行带的循环点。使用别的赋值时，
同带的点要么仍在右移环上，要么固定。不同带永远互不干扰。
-/
namespace LoopLock.Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {r d e : Int}

def lane (n : Int) (z : Int → Int → Int) (r d : Int) : Cell := canon n (r-z r d,d)

def ends (I : Type) (b : Bool) : I → Bool := fun _ => b

theorem lane_col (n : Int) (z : Int → Int → Int) (r d : Int) : (lane n z r d).2=d%n := rfl

theorem separated_digits {r n : Int} (hn : 3≤n) {a b : Int}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (eq : (r-a)%n=(r-b)%n) : a=b := by
  have h := add_congr eq (1-r)
  rw [show r-a+(1-r)=1-a by omega,show r-b+(1-r)=1-b by omega] at h
  have same := canonical_eq (a:=1-a) (b:=1-b) (by omega) (by omega) h
  omega

namespace Spec

theorem inner (h : Spec n rows cols ρ c x) (w : I → Bool) (r d : Int) :
    inside n (lane n (x w) r d) :=
  canon_inside (by have := h.large; omega) _

theorem cycle_point (h : Spec n rows cols ρ c x) (w : I → Bool) (r : Int) (de : d%n=e%n) :
    lane n (x w) r d=lane n (x w) r e := by
  rw [lane,lane,(h.cycle w r).byMod de]
  exact canon_same.mpr ⟨rfl,de⟩

theorem lane_inj (h : Spec n rows cols ρ c x) (u v : I → Bool) (hr : r ∈ rows) (d : Int) :
    lane n (x u) r d=lane n (x v) r d ↔ x u r d=x v r d := by
  constructor
  · intro eq
    exact separated_digits h.large ((h.layout u).bits r hr d)
      ((h.layout v).bits r hr d) (congrArg Prod.fst eq)
  intro eq
  rw [lane,lane,eq]

theorem advance (h : Spec n rows cols ρ c x) (w : I → Bool) (hr : r ∈ rows) (d : Int) :
    puzzle n rows (x w) (lane n (x w) r d)=lane n (x w) r (d+1) := by
  rw [puzzle,lane,target_same (h.cycle w) (canon_same.mp (canon_idem n _))]
  exact target_ring (layout_separates (h.layout w)) hr d

theorem cross (h : Spec n rows cols ρ c x) (u v : I → Bool)
    {s : Int} (hr : r ∈ rows) (hs : s ∈ rows) (ne : r≠s) (d : Int) :
    (r-x u r d)%n ≠ (s-x v s d)%n := by
  intro eq
  have a := (h.layout u).bits _ hr d
  have b := (h.layout v).bits _ hs d
  have same := add_congr eq (x v s d)
  rw [show r-x u r d+x v s d=r+(x v s d-x u r d) by omega,
    show s-x v s d+x v s d=s by omega] at same
  exact (h.layout u).sep r s hr hs ne _ (by omega) (by omega) same

theorem idle (h : Spec n rows cols ρ c x) (u v : I → Bool)
    (hr : r ∈ rows) (ne : x u r d≠x v r d) :
    puzzle n rows (x v) (lane n (x u) r d)=lane n (x u) r d := by
  rw [puzzle,lane,target_same (h.cycle v) (canon_same.mp (canon_idem n _))]
  apply target_fixed
  intro s hs
  by_cases rs : r=s
  · subst s
    intro eq
    exact ne ((h.lane_inj u v hr d).mp (canon_same.mpr ⟨eq,rfl⟩))
  exact h.cross u v hr hs rs d

theorem same_row (h : Spec n rows cols ρ c x) (u v w : I → Bool)
    (hr : r ∈ rows) (eq : x u r=x v r) (d : Int) :
    puzzle n rows (x u) (lane n (x w) r d)=puzzle n rows (x v) (lane n (x w) r d) := by
  by_cases a : x w r d=x u r d
  · have b := a.trans (congrFun eq d)
    rw [(h.lane_inj w u hr d).mpr a,h.advance u hr]
    rw [←(h.lane_inj w u hr d).mpr a,(h.lane_inj w v hr d).mpr b,h.advance v hr]
    exact (h.lane_inj u v hr _).mpr (congrFun eq _)
  have b : x w r d≠x v r d := fun g => a (g.trans (congrFun eq d).symm)
  rw [h.idle w u hr a,h.idle w v hr b]

#print axioms lane_inj
#print axioms advance
#print axioms idle
#print axioms same_row

end Spec

end LoopLock.Choice
