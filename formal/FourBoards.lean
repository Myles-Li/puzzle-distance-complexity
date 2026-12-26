-- SPDX-License-Identifier: MIT
-- 两组独立的三循环恰好产生四张可解盘。四张的精确距离已在 FourPaths 中逐张给出。
import FourPaths
import sparse.BoardParity
import sparse.ExactLocal
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
namespace GuideFour
open SlideCore ExactShift

def fromEither (A : Board) (p : Cell) :=
  A p=table 152746380 p ∨ A p=table 362148750 p

def Completion (A : Board) :=
  Regular 3 A ∧ ∀ p, inside 3 p → fromEither A p

theorem cycle {A : Board} (h : Regular 3 A) {x y z a b c : Cell}
    (xy : x≠y) (yz : y≠z) (xz : x≠z)
    (v : A x=a ∨ A x=c) (w : A y=b ∨ A y=a) (u : A z=c ∨ A z=b) :
    (A x=a ∧ A y=b ∧ A z=c) ∨ (A x=c ∧ A y=a ∧ A z=b) := by
  rcases v with p|p
  · have q := w.resolve_right (fun e => xy (h.inj (p.trans e.symm)))
    exact .inl ⟨p,q,u.resolve_right (fun e => yz (h.inj (q.trans e.symm)))⟩
  have q := u.resolve_left (fun e => xz (h.inj (p.trans e.symm)))
  exact .inr ⟨p,w.resolve_left (fun e => yz (h.inj (e.trans q.symm))),q⟩

theorem tab_eq {A : Board} {k : Nat} (f : Regular 3 A)
    (u : ∀ p, p∈cells → A p=table k p) : A=table k := by
  funext p
  by_cases h : inside 3 p
  · exact u _ ((inside_iff _).mpr h)
  have e : A p=p := Classical.byContradiction (fun b => h (f.ok _ b))
  exact e.trans (outside k p h).symm

theorem nine {A : Board} {k : Nat} (h : Regular 3 A)
    (p : A (0,0)=table k (0,0)) (q : A (0,1)=table k (0,1)) (r : A (0,2)=table k (0,2))
    (s : A (1,0)=table k (1,0)) (t : A (1,1)=table k (1,1)) (u : A (1,2)=table k (1,2))
    (v : A (2,0)=table k (2,0)) (w : A (2,1)=table k (2,1)) (x : A (2,2)=table k (2,2)) :
    A=table k := by
  refine tab_eq h ?_
  intro z hz
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact s
  · exact t
  · exact u
  · exact v
  · exact w
  exact x

theorem forced {A : Board} (h : Completion A) :
    A=table 152746380 ∨ A=table 362148750 ∨ A=table 352146780 ∨ A=table 162748350 := by
  have choice : ∀ p, p∈cells → fromEither A p := fun p u => h.2 p ((inside_iff _).mp u)
  have left := cycle h.1 (x:=(0,0)) (y:=(1,0)) (z:=(2,0)) (a:=(0,0)) (b:=(2,0)) (c:=(0,2))
    (by decide) (by decide) (by decide)
    (choice _ (by decide)) (choice _ (by decide)) (choice _ (by decide))
  have right := cycle h.1 (x:=(0,1)) (y:=(2,1)) (z:=(1,2)) (a:=(1,1)) (b:=(2,1)) (c:=(1,2))
    (by decide) (by decide) (by decide)
    (choice _ (by decide)) (choice _ (by decide)) (choice _ (by decide))
  have p : A (0,2)=(0,1) := (choice (0,2) (by decide)).elim id id
  have q : A (1,1)=(1,0) := (choice (1,1) (by decide)).elim id id
  have r : A (2,2)=(2,2) := (choice (2,2) (by decide)).elim id id
  rcases left with ⟨a,b,c⟩|⟨a,b,c⟩ <;> rcases right with ⟨d,e,f⟩|⟨d,e,f⟩
  · exact .inl (nine h.1 a d p b q f c e r)
  · exact .inr (.inr (.inr (nine h.1 a d p b q f c e r)))
  · exact .inr (.inr (.inl (nine h.1 a d p b q f c e r)))
  exact .inr (.inl (nine h.1 a d p b q f c e r))

def allowed (k : Nat) := cells.all (fun p => decide (table k p=table 152746380 p ∨ table k p=table 362148750 p))

theorem admission {k m : Nat} {p : Cell} (a : Exact (table k) p m) (h : allowed k=true) :
    Completion (table k) := by
  refine ⟨(SampleFlux.moved a.2.1.reverse (regular_id 3)).1,?_⟩
  intro v hv
  unfold fromEither
  exact of_decide_eq_true (List.all_eq_true.mp h v ((inside_iff _).mpr hv))

theorem four (A : Board) :
    Completion A ↔ A=table 152746380 ∨ A=table 362148750 ∨ A=table 352146780 ∨ A=table 162748350 := by
  refine ⟨forced,?_⟩
  rintro (rfl|rfl|rfl|rfl)
  · exact admission first (by decide)
  · exact admission second (by decide)
  · exact admission mixed (by decide)
  exact admission last (by decide)

theorem worst (k : Nat) : (∀ A, Completion A → Run 3 A id (2,2) (corner 3) k) ↔ 14≤k := by
  constructor
  · exact fun h => last.2.2 _ (h _ (admission last (by decide)))
  intro h A e
  rcases (four A).mp e with rfl|rfl|rfl|rfl
  · exact first.2.1.weaken (by omega)
  · exact second.2.1.weaken (by omega)
  · exact mixed.2.1.weaken (by omega)
  exact last.2.1.weaken h

#print axioms four
#print axioms worst
end GuideFour
