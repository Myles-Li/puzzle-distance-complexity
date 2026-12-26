-- SPDX-License-Identifier: MIT
-- 有解性无条件、任意真连续子路最优、若能改进则恰少两步且改走另一侧。此处先以左上角为空格。
import TileGuard
namespace TileNet.Frame
open AIG DirectedTRVB Physical SwitchCost
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)} {f : ArcNet.Network B}
    {φ : Vertex (Option I) (Option G) → B} {a : Tiles.Map} {m n s : Nat}
    {pick : Fin m → I} {seed : Bits m}
    {p : AIG.Frame.Program (Guard.circuit d) is gs none f φ}
    {one : Marked.Injective pick} (h : Printed p (obs pick) (obs_one one) 1 seed a n)
    {β : Pos n} (l : AIG.Layers d)

def Promise (β : Pos n) (A : Board n) (H : Prop) :=
  ∃ qs, Walk β A β qs id β ∧ BothEnds β qs true ∧ ProperGeodesics β A qs ∧
    (ShortestClosed β A qs ↔ ¬ H) ∧
    ((∃ alt, Walk β A β alt id β ∧ alt.length+2=qs.length) ↔ H) ∧
    ∀ alt, Walk β A β alt id β → alt.length<qs.length →
      alt.length+2=qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb

theorem promise (home : emb β=corner0) :
    Promise β (h.board β) (extendsSat l pick seed) := by
  obtain ⟨qs,w,len,ends,proper⟩ := baseline (one:=one) h l home
  have cheaper := saves (one:=one) h l home
  rw [← len] at cheaper
  have clean : ∀ alt, Walk β (h.board β) β alt id β → alt.length<qs.length →
      alt.length+2=qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
    intro alt legal short
    rw [len] at short ⊢
    obtain ⟨gap,dir,avoid,_⟩ := legal.cheaper (h.placed.static home) rfl short
    exact ⟨gap,dir,avoid⟩
  refine ⟨qs,w,ends,proper,?_,?_,clean⟩
  · constructor
    · intro best sat
      obtain ⟨path,legal,lt⟩ := cheaper.mpr sat
      exact Nat.not_lt_of_le (best.2 path legal) lt
    intro unsat
    exact ⟨w,fun other legal => Nat.le_of_not_lt
      (fun short => unsat (cheaper.mp ⟨other,legal,short⟩))⟩
  constructor
  · rintro ⟨path,legal,gap⟩
    exact cheaper.mp ⟨path,legal,by omega⟩
  intro sat
  obtain ⟨path,legal,lt⟩ := cheaper.mpr sat
  exact ⟨path,legal,(clean path legal lt).1⟩

def origin (e : Enum B) (m s : Nat) : Pos (span e m s) :=
  (⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩)

theorem promise_layout (p : AIG.Frame.Program (Guard.circuit d) is gs none f φ)
    (pick : Fin m → I) (one : Marked.Injective pick) (seed : Bits m)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    ∃ A, Promise (origin (AIG.Frame.data p) m s) A (extendsSat l pick seed) := by
  obtain ⟨h⟩ := print p (obs pick) (obs_one one) seed layout localOK fib (Nat.le_refl 1)
  exact ⟨_,promise (one:=one) h l (β:=origin (AIG.Frame.data p) m s) rfl⟩

theorem promise_bare (p : AIG.Frame.Program (Guard.circuit d) is gs none f φ)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    ∃ A, Promise (origin (AIG.Frame.data p) 0 s) A (∃ x, eval l x=true) := by
  let pick : Fin 0 → I := Fin.elim0
  let seed : Bits 0 := Fin.elim0
  have one : Marked.Injective pick := fun {j} => Fin.elim0 j
  have eq : extendsSat l pick seed = (∃ x, eval l x=true) := by
    apply propext
    exact ⟨fun ⟨x,v,_⟩ => ⟨x,v⟩, fun ⟨x,v⟩ => ⟨x,v,fun j => Fin.elim0 j⟩⟩
  rw [← eq]
  exact promise_layout l p pick one seed layout localOK fib

#print axioms promise
#print axioms promise_layout
#print axioms promise_bare
end TileNet.Frame
