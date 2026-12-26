-- SPDX-License-Identifier: MIT
import GridFlex
import TileMixed

/-!
真段替换图的连通性。每条最短解的首尾都贴同一方向时，
两条最短解可由真段替换相通恰当且仅当方向相同。
-/
namespace Grid.Census
open Physical PuzzleLogic SwitchCost TileNet TileNet.Tie TileNet.Ends
variable {n : Nat} {β : Pos n} {A : Board n} {u v : List (Pos n)} {i j : Bool}

def FixedEnds (β : Pos n) (A : Board n) : Prop :=
  ∀ w, Optimal (ordinary β) A w → ∃ i, OnlySide β w i

theorem read_key {u s : List (Pos n)} {a b : Pos n}
    (h : u.map turn=a::b::s) (e : emb b=sideStep i) : key u=i := by
  cases u with
  | nil => contradiction
  | cons p u =>
    cases u with
    | nil => simp at h
    | cons q t =>
      simp only [List.map_cons,List.cons.injEq] at h
      change decide (emb (turn q)=sideStep true)=i
      rw [h.2.1,e]
      cases i <;> decide

theorem labels_ends (h : OnlySide β u i) : front β u=i ∧ back β u=i ∧ 0<u.length := by
  obtain ⟨q,s,t,e,start,finish⟩ := h.1
  have a : (β::u).map turn=turn β::q::s := by rw [List.map_cons,start]
  have b : (β::u).reverse.map turn=turn β::q::t := by
    rw [←List.reverse_map,List.map_cons,finish]
  refine ⟨read_key a e,read_key b e,?_⟩
  have len := congrArg List.length start
  simp only [List.length_map,List.length_cons] at len
  omega

theorem no_crossing (h : FixedEnds β A) (o : Optimal (ordinary β) A u) :
    ¬Crossing β A u := by
  rintro ⟨v,p,cross⟩
  obtain ⟨i,a⟩ := h _ o
  obtain ⟨j,b⟩ := h _ p
  obtain ⟨fa,ba,_⟩ := labels_ends a
  obtain ⟨fb,bb,_⟩ := labels_ends b
  simp only [Mixed,fa,ba,fb,bb] at cross
  rcases cross with ⟨x,y⟩|⟨y,x⟩ <;> exact y x

theorem link (c : Corner β) (b : A β=β) (h : FixedEnds β A)
    (o : Optimal (ordinary β) A u) (p : Optimal (ordinary β) A v)
    (x : Starts u i) (y : Starts v j) :
    (Edge β u v ↔ i=j) ∧ (Connected β A u v ↔ i=j) := by
  obtain ⟨r,a⟩ := h _ o
  obtain ⟨s,d⟩ := h _ p
  obtain ⟨fa,ba,l⟩ := labels_ends a
  obtain ⟨fb,bb,_⟩ := labels_ends d
  rw [a.starts.unique x] at fa ba
  rw [d.starts.unique y] at fb bb
  rw [connected_iff c b l o p,contacts c b o p l,fa,ba,fb,bb]
  simp only [or_self,no_crossing h o,or_false,and_self]

theorem both_ways (c : Corner β) (b : A β=β) (h : FixedEnds β A) :
    Disconnected β A ↔ Via β A false ∧ Via β A true := by
  constructor
  · rintro ⟨u,o,v,p,no⟩
    obtain ⟨i,a⟩ := h _ o
    obtain ⟨j,d⟩ := h _ p
    have ne : i≠j := fun eq => no ((link c b h o p a.starts d.starts).2.mpr eq)
    have x : Via β A i := ⟨_,o,a.starts⟩
    have y : Via β A j := ⟨_,p,d.starts⟩
    cases i <;> cases j <;> first | contradiction | exact ⟨x,y⟩ | exact ⟨y,x⟩
  rintro ⟨⟨u,o,x⟩,⟨v,p,y⟩⟩
  exact ⟨_,o,_,p,fun t => Bool.false_ne_true ((link c b h o p x y).2.mp t)⟩

#print axioms labels_ends
#print axioms no_crossing
#print axioms link
#print axioms both_ways
end Grid.Census
