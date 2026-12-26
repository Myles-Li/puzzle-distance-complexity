-- SPDX-License-Identifier: MIT
-- 标准右下角盘面与步数上界在同一个结论内。对满足二步差承诺的任意展示解均适用。
import TileLength
namespace TileNet.Frame
open AIG Physical PuzzleLogic DirectedTRVB
variable {n m s : Nat} {a : Tiles.Map} {A : Board n} {β : Pos n}
    {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum (Option I)} {gs : Enum (Option G)} {f : ArcNet.Network B}
    {φ : Vertex (Option I) (Option G) → B}

def ShortDisplay (β : Pos n) (A : Board n) :=
  ∀ w, (ordinary β).valid A w →
    (∀ u, (ordinary β).valid A u → u.length<w.length → u.length+2=w.length) →
    w.length ≤ 2*(n*n)

theorem short_of_route (big : 17≤n) {w : List (Pos n)} (ok : (ordinary β).valid A w)
    (len : 1300*w.length≤1950*(n*n)+2*n) : ShortDisplay β A := by
  intro u _ gap
  have h : u.length≤w.length+2 := by
    by_cases lt : w.length<u.length
    · exact Nat.le_of_eq (gap w ok lt).symm
    omega
  have sq : n≤n*n := Nat.le_mul_of_pos_right n (by omega)
  omega

def Bounded (n : Nat) (H : Prop) :=
  ∃ β : Pos n, ∃ A : Board n, StandardPromise β A H ∧ ShortDisplay β A ∧
    ∀ u, TileCharge.MD (emb (A u)) (emb u)≤2

variable (l : AIG.Layers d) (p : AIG.Frame.Program (Guard.circuit d) is gs none f φ)

theorem bounded (pick : Fin m → I) (one : Marked.Injective pick) (seed : SwitchCost.Bits m)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    Bounded (span (AIG.Frame.data p) m s) (extendsSat l pick seed) := by
  obtain ⟨h⟩ := print p (obs pick) (obs_one one) seed layout localOK fib (Nat.le_refl 1)
  let β := origin (AIG.Frame.data p) m s
  have home : emb β=corner0 := rfl
  have promised := promise (one:=one) h l home
  obtain ⟨w,legal,len,_⟩ := baseline (one:=one) h l home
  have win := turn_solve (β:=β) (A:=h.board β) legal
  have cap := (h.length_limit (side_pos localOK)).1
  have upper := Nat.le_trans (Nat.le_of_eq len) h.kit.plan.reference_ok
  refine ⟨_,_,promised.standard home,?_,rotated_distance (h.placed.static home) h.kit.raw.cover⟩
  have big : 17≤span (AIG.Frame.data p) m s := Nat.le_add_left _ _
  refine short_of_route (w:=w.map turn) big ⟨turn β,win⟩ ?_
  rw [List.length_map]
  exact Nat.le_trans (Nat.mul_le_mul_left _ upper) cap

theorem bounded_bare (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    Bounded (span (AIG.Frame.data p) 0 s) (∃ x, eval l x=true) := by
  let pick : Fin 0 → I := Fin.elim0
  let seed : SwitchCost.Bits 0 := Fin.elim0
  have one : Marked.Injective pick := fun {j} => Fin.elim0 j
  have eq : extendsSat l pick seed = (∃ x, eval l x=true) := by
    apply propext
    exact ⟨fun ⟨x,v,_⟩ => ⟨x,v⟩, fun ⟨x,v⟩ => ⟨x,v,fun j => Fin.elim0 j⟩⟩
  rw [← eq]
  exact bounded l p pick one seed layout localOK fib

#print axioms short_of_route
#print axioms bounded
#print axioms bounded_bare
end TileNet.Frame
