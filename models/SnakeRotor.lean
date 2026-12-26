-- SPDX-License-Identifier: MIT
-- 九格小盘。归位挡牌借出并归还一次，四格轮换需四步。
import StairWord
namespace MDStair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
set_option maxHeartbeats 900000
variable {N n s : Nat} {A B : Normal N} {X : Normal n} {W : Window n N}
  {l : List (Number N)}

-- 每块牌的起终点矩形均避开空格。无外来空位时，连第一步下降都无法进行。
def Locked (X : Normal n) :=
  ∀ i, Geo.md (X.1 i) (corner n)+Geo.md (corner n) (cell n i)≠
       Geo.md (X.1 i) (cell n i)

namespace Rotor
def word : List Pos := [(2,3),(2,2),(1,2),(1,3),(2,3),(3,3)]
def path : List Pos := [(3,3),(2,3),(2,2),(1,2),(1,3),(2,3)]
def rotor : Normal 3 := roll 3 path

def Good (N : Nat) : List Pos → Prop
  | [] => True
  | p::l => InBoard N p ∧ Adj p (first N l) ∧ Good N l

theorem playable {v : List Pos} (pos : 0<N) (h : Good N v) :
    Filled N (roll N v) ∧ Track (roll N v) (rest N v) (rowGoal N) := by
  induction v with
  | nil => exact ⟨goal_full pos,.nil _⟩
  | cons p l ih =>
    obtain ⟨ok,q⟩ := ih h.2.2
    have e := into ok h.1 (by rw [blank_roll]; exact h.2.1)
    refine ⟨advance ok e,?_⟩
    change Track _ (l++[corner N]) _
    rw [order_roll]
    exact .cons (edge_rev e) q

theorem good : Good 3 path := by
  simp only [path,Good,first,InBoard,Adj,corner]
  decide

theorem full : Filled 3 rotor := (playable (by decide : 0<3) good).1
theorem track : Track rotor word (rowGoal 3) := (playable (by decide : 0<3) good).2
theorem blank : rotor.2=corner 3 := rfl
theorem score : Geo.score 3 rotor=4 := by decide
theorem short : ∀ i, Geo.weight (rowGoal 3) rotor i≤2 := by decide
theorem locked : Locked rotor := by unfold Locked; decide
theorem moved : rotor≠rowGoal 3 := by
  intro eq
  have h := score
  rw [eq,Geo.zero_score] at h
  contradiction

end Rotor

namespace Window

theorem locked_exit (f : Filled n X) (x : X.2=corner n) (lock : Locked X)
    (copy : W.Copy X B) {C : Normal N} (e : RealEdge N B C)
    (i : Number n) (hit : B.1 (W.label i)=C.2)
    (down : Geo.weight (rowGoal N) C (W.label i)+1=Geo.weight (rowGoal N) B (W.label i)) :
    False := by
  have eq : Geo.md (place n W.o (X.1 i)) B.2+Geo.md B.2 (cell N (W.label i)) =
      Geo.md (place n W.o (X.1 i)) (cell N (W.label i)) := by
    rw [←copy i,md_swap B.2,md_swap (B.1 _) (cell _ _)]
    have one : Geo.md (B.1 (W.label i)) B.2 =1 := by
      rw [hit]
      have near := e.2.2.1
      unfold Adj at near
      unfold Geo.md
      omega
    change Geo.md (cell N (W.label i)) (C.1 _) +1=
      Geo.md (cell N (W.label i)) (B.1 _) at down
    rw [log_swap e hit] at down
    omega
  have within := in_rect (W:=W) (put_old W.o (f.1.labeled i)) (W.core i).1 eq
  have ne : undo n W.o B.2 ≠ X.2 := by
    intro he
    apply lock i
    rw [W.dest,← dist_undo n W.o _ B.2,← dist_undo n W.o B.2,
      ← dist_undo n W.o (place _ _ _) (place _ _ _),he,x,cancel,cancel] at eq
    exact eq
  obtain ⟨j,hj⟩ := f.2 _ within ne
  apply e.1.apart (W.label j)
  rw [copy j,hj,cancel_back]

theorem frozen (f : Filled n X) (x : X.2=corner n) (lock : Locked X)
    (copy : W.Copy X A) (p : Log A s B l)
    (off : ∀ i, W.label i ∉ l) : W.Copy X B := by
  induction p with
  | root => exact copy
  | @good _ U V v j _ e hit down ih =>
    have h := ih off
    intro i
    by_cases eq : W.label i=j
    · subst j
      exact (locked_exit f x lock h e i hit down).elim
    rw [log_still e hit eq,h i]
  | @bad _ U V v j _ e hit _ ih =>
    have h := ih (fun i m => off i (List.mem_cons_of_mem _ m))
    intro i
    have ne : W.label i≠j := fun t => off i (List.mem_cons.mpr (Or.inl t))
    rw [log_still e hit ne,h i]

theorem charge (f : Filled n X) (x : X.2=corner n) (lock : Locked X)
    (moved : X≠rowGoal n) (copy : W.Copy X A) (p : Log A s (rowGoal N) l) :
    ∃ j, j∈l ∧ Core n W.o (cell N j) := by
  apply Classical.byContradiction
  intro h
  have fixed := frozen f x lock copy p (fun i m => h ⟨_,m,W.core i⟩)
  apply moved
  refine Prod.ext ?_ x
  funext i
  exact put_inj n W.o ((fixed i).symm.trans (W.dest i))

#print axioms charge
end Window
end MDStair

