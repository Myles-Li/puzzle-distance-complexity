-- SPDX-License-Identifier: MIT
-- 把原角格区域映回右下角盘。廉价一侧出现时，较贵相邻格一旦出现只能是叶子。
import TileExcess
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β p q v h : Pos n} {A B C : Board n} {w u : List (Pos n)}

def trace (p : Pos n) (w : List (Pos n)) := (turn p :: w.map turn).map emb
def Thin (β : Pos n) (w : List (Pos n)) := ¬Wide (trace β w)
def Upper (β : Pos n) (w : List (Pos n)) := avoids β w false

def Leaf (β v p : Pos n) (w : List (Pos n)) :=
  ∀ q, q∈p::w → Adj (emb v) (emb q) → q=β

theorem seen {i : Bool} (atp : atSide i p) (mem : p∈β::w) :
    sideStep i ∈ trace β w :=
  List.mem_map.mpr ⟨turn p,List.mem_map.mpr ⟨p,mem,rfl⟩,atp⟩

theorem find_side (cheap : ¬Upper β u) : ∃ h, atSide false h ∧ h∈β::u := by
  apply Classical.byContradiction
  exact fun no => cheap (fun x mem atx => no ⟨x,atx,mem⟩)

theorem leaf (c : Corner β) (thin : Thin β u) (cheap : ¬Upper β u)
    (near : atSide true v) (visit : v∈β::u) : Leaf β v β u := by
  obtain ⟨x,side,hx⟩ := find_side cheap
  intro q mem edge
  have e := turn_adj edge
  have loc : emb (turn v)=(0,1) := near
  rw [loc] at e
  have nonneg : 0≤(emb (turn q)).1 := Int.ofNat_nonneg _
  have use : emb (turn q)∈trace β u :=
    List.mem_map.mpr ⟨turn q,List.mem_map.mpr ⟨q,mem,rfl⟩,rfl⟩
  have cases : emb (turn q)=corner0 ∨ emb (turn q)=(1,1) ∨ emb (turn q)=(0,2) := by
    change ((emb (turn q)).1,(emb (turn q)).2)=(0,0) ∨ ((emb (turn q)).1,(emb (turn q)).2)=(1,1) ∨ ((emb (turn q)).1,(emb (turn q)).2)=(0,2)
    simp only [Adj,corner0,Prod.mk.injEq] at e ⊢
    omega
  rcases cases with low|left|right
  · exact (turn_same _ _).mp (emb_inj (low.trans (home c).symm))
  · exact False.elim (thin ⟨seen side hx,seen near visit,.inl (left ▸ use)⟩)
  exact False.elim (thin ⟨seen side hx,seen near visit,.inr (right ▸ use)⟩)

theorem split_side (c : Corner β) (a : atSide true v) (b : atSide false h) :
    v≠β ∧ h≠β ∧ v≠h := by
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst v
    have bad := a.symm.trans (home c)
    contradiction
  · intro eq
    subst h
    have bad := b.symm.trans (home c)
    contradiction
  intro eq
  subst h
  have bad := a.symm.trans b
  contradiction

theorem neighbors (c : Corner β) (a : atSide true v) (b : atSide false h)
    (edge : Adj (emb β) (emb p)) : p=v ∨ p=h := by
  by_cases t : atSide true p
  · exact .inl (one_side t a)
  exact .inr (one_side (forced (i:=false) c edge t) b)

def readCorner (β v h p : Pos n) (A : Board n) :=
  if p=β ∨ p=v then A h else A β

theorem fixed (c : Corner β) (a : atSide true v) (b : atSide false h)
    (walk : Walk β A p w B q) (tip : Leaf β v p w) :
    readCorner β v h p A=readCorner β v h q B := by
  induction walk with
  | stop => rfl
  | @step A B p q r qs hole edge tail ih =>
    have t : Leaf β v q qs := fun x m => tip x (List.mem_cons_of_mem _ m)
    refine Eq.trans ?_ (ih t)
    obtain ⟨x,y,z⟩ := split_side c a b
    by_cases out : p=β
    · subst p
      rcases neighbors c a b edge with e|e <;> subst q <;>
        simp [readCorner,trade,x,y,z,Ne.symm z]
    by_cases back : q=β
    · subst q
      rcases neighbors c a b (other_way edge) with e|e <;> subst p <;>
        simp [readCorner,trade,x,y,z,Ne.symm z]
    have ne : p≠v := fun eq => back (tip q (by simp) (eq ▸ edge))
    have nf : q≠v := fun eq => out (tip p (by simp) (eq ▸ other_way edge))
    simp [readCorner,trade,ne,nf,out,back,Ne.symm out,Ne.symm back]

theorem costly_label (c : Corner β) (a : atSide true v) (upper : Upper β w)
    (atp : At β A w B p) (off : p≠β) : B β=A v := by
  obtain ⟨s,t,rfl,l,_⟩ := atp
  have t := conserved c a l (left_avoids upper)
  simpa only [flag,if_pos rfl,if_neg off] using t.symm

theorem cheap_label (c : Corner β) (a : atSide true v) (b : atSide false h)
    (thin : Thin β u) (cheap : ¬Upper β u) (atp : At β A u B p)
    (off : p≠β) (far : p≠v) : B β=A h := by
  obtain ⟨s,t,rfl,l,_⟩ := atp
  by_cases visit : v∈β::(s++t)
  · have tip := leaf c thin cheap a visit
    have before : Leaf β v β s := fun x m => tip x (List.mem_append_of_mem_left t m)
    have g := fixed c a b l before
    simpa [readCorner,off,far] using g.symm
  have no : avoids β (s++t) true := fun x m atx => visit ((one_side atx a) ▸ m)
  have g := conserved c b l (left_avoids no)
  simpa only [flag,if_pos rfl,if_neg off] using g.symm

#print axioms leaf
#print axioms fixed
#print axioms cheap_label
end TileNet.Plateau


