-- SPDX-License-Identifier: MIT
-- 两条路线的内部状态相互隔离。坐标与标签均按右下角标准盘解释。
import TileWitness
namespace TileNet.Separation
open TileCharge Physical PuzzleLogic
variable {n : Nat} {β p r t : Pos n} {A B : Board n} {w : List (Pos n)} {i : Bool}

-- 旋转仅用于识别角格的两个邻格，棋盘和滑步本身始终在原坐标中。
def atSide (i : Bool) (p : Pos n) := emb (turn p)=sideStep i
def avoids (p : Pos n) (w : List (Pos n)) (i : Bool) :=
  ∀ x, x∈p::w → ¬ atSide i x

def Mid (β : Pos n) (A : Board n) (w : List (Pos n)) (B : Board n) (p : Pos n) :=
  ∃ s t, s≠[] ∧ t≠[] ∧ w=s++t ∧ Walk β A β s B p ∧ Walk β B p t id β

theorem no_visit (h : sideStep i ∉ (turn p::w.map turn).map emb) : avoids p w i := by
  intro x mem eq
  exact h (List.mem_map.mpr ⟨turn x,List.mem_map.mpr ⟨x,mem,rfl⟩,eq⟩)

theorem home (h : Corner β) : emb (turn β)=corner0 := by
  simp only [emb,turn,flipFin,corner0,Prod.mk.injEq]
  unfold Corner at h
  omega

theorem one_side (hp : atSide i p) (hr : atSide i r) : p=r :=
  (turn_same _ _).mp (emb_inj (hp.trans hr.symm))

theorem forced (c : Corner β) (edge : Adj (emb β) (emb p))
    (ok : ¬atSide (!i) p) : atSide i p := corner_step (home c) (turn_adj edge) ok

-- 角格暂空时，读其唯一被允许进入的邻格；角格有牌时，读角格。该标签在整条路上不变。
def flag (β t p : Pos n) (B : Board n) := if p=β then B t else B β

theorem conserved (c : Corner β) (loc : atSide i t)
    (walk : Walk β A p w B r) (avoid : avoids p w (!i)) :
    flag β t p A=flag β t r B := by
  induction walk with
  | stop => rfl
  | @step A B p q y qs hole edge next ih =>
    have tail : avoids q qs (!i) := fun x h => avoid x (List.mem_cons_of_mem _ h)
    refine Eq.trans ?_ (ih tail)
    by_cases a : p=β
    · subst p
      have eq := one_side (forced c edge (tail q (by simp))) loc
      have ne := apart edge
      subst t
      simp [flag,trade,ne]
    by_cases b : q=β
    · subst q
      have eq := one_side (forced c (other_way edge) (avoid p (by simp))) loc
      subst t
      simp [flag,trade,a]
    simp [flag,trade,a,b,Ne.symm a,Ne.symm b]

theorem left_avoids {s t : List (Pos n)} (h : avoids β (s++t) i) :
    avoids β s i :=
  fun x mem => h x (List.mem_append_of_mem_left t mem)

theorem right_avoids {s t : List (Pos n)} (h : avoids β (s++t) i)
    (walk : Walk β A β s B p) : avoids p t i := by
  intro x mem
  rcases List.mem_cons.mp mem with eq | suffix
  · subst x
    exact left_avoids h _ walk.last
  exact h _ (List.mem_append_of_mem_right (β::s) suffix)

def Blocks (β : Pos n) (A : Board n) (w : List (Pos n)) (i : Bool) :=
  ∀ u, Walk β A β u id β → u.length<w.length → avoids β u i

theorem no_return (c : Corner β) (avoid : avoids β w (!i)) (block : Blocks β A w i)
    (inside : Mid β A w B p) : p≠β := by
  intro eq
  subst p
  obtain ⟨s,t,ns,nt,rfl,left,right⟩ := inside
  have l := left_avoids avoid
  have r := right_avoids avoid left
  obtain ⟨xs,back,rev,_⟩ := left.reverse
  have ra : avoids β xs (!i) := by
    intro x mem
    rw [rev] at mem
    have revMem : emb x∈((β::s).reverse).map emb := List.mem_map.mpr ⟨_,mem,rfl⟩
    rw [← List.reverse_map] at revMem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp ((mem_rev _ _).mp revMem)
    exact l x ((emb_inj eq) ▸ hy)
  have len := congrArg List.length rev
  simp only [List.length_cons,List.length_reverse] at len
  cases back with
  | stop => simp at len; exact ns (List.length_eq_zero.mp len)
  | @step _ _ _ x _ ys _ e h =>
    have a := forced c e (ra _ (by simp))
    cases right with
    | stop => contradiction
    | @step _ _ _ y _ zs _ f k =>
      have b := forced c f (r _ (by simp))
      have same := one_side a b
      subst y
      obtain ⟨ws,fw,path,_⟩ := h.reverse
      have len' := congrArg List.length path
      simp only [List.length_cons,List.length_reverse] at len'
      have less : (ws++zs).length < (s++x::zs).length := by
        simp only [List.length_append,List.length_cons] at len ⊢
        omega
      exact block _ (fw.join k) less x (List.mem_append_of_mem_left zs fw.last) a

#print axioms conserved
#print axioms no_return
end TileNet.Separation
