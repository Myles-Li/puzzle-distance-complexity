-- SPDX-License-Identifier: MIT
-- 加框仍可逐步写出走法。先左行到旧角，照抄旧解，最后右行归位。
import StairRoute
import PadRide
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1400000
variable {n t k j s u : Nat} {X : Normal n} {l L : List (Number n)}
  {U V A B : Normal (n+t)} {i d : Number n}

open MDStair
variable {N : Nat} {Y : Normal n} {D : Normal N} {w : List Pos}

def enter (N : Nat) : Nat → List Pos
  | 0 => []
  | k+1 => enter N k ++ [foot N (k+1)]

def exitTo (N : Nat) : Nat → List Pos
  | 0 => []
  | k+1 => foot N k :: exitTo N k

def framed (n t : Nat) (w : List Pos) :=
  enter (n+t) t ++ w.map (up t) ++ exitTo (n+t) t

theorem framed_size (n t : Nat) (w : List Pos) :
    (framed n t w).length=w.length+2*t := by
  have len (N k : Nat) : (enter N k).length=k ∧ (exitTo N k).length=k := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => simp [enter,exitTo,ih.1,ih.2]
  simp only [framed,List.length_append,List.length_map,(len _ t).1,(len _ t).2]
  omega

theorem turns (ok : Filled N D) (b : D.2=corner N) (small : k<N) :
    Track D (enter N k) (crawl D k) ∧ Track (crawl D k) (exitTo N k) D := by
  induction k with
  | zero => exact ⟨.nil _,.nil _⟩
  | succ k ih =>
    obtain ⟨a,z⟩ := ih (by omega)
    have f := (crawl_ok ok b (show k<N by omega)).2
    have c : (crawl D k).2=foot N k := crawl_foot b _
    have fit : InBoard N (foot N (k+1)) := by simp only [InBoard,foot]; omega
    have p : Adj (crawl D k).2 (foot N (k+1)) := by
      rw [c]; exact Or.inl ⟨rfl,.inr (by simp only [foot]; omega)⟩
    have d : foot N (k+1)≠(crawl D k).2 := by
      rw [c]; intro eq; have e := congrArg Prod.snd eq; simp only [foot] at e; omega
    have e : RealEdge N (crawl D k) (crawl D (k+1)) := ⟨f.1,fit,p,rfl,f.2 _ fit d⟩
    rw [exitTo,←c]
    exact ⟨a.join (.cons e (.nil _)),.cons (edge_rev e) z⟩

theorem ride (x : Copy X U) (b : U.2=up t X.2) (ok : Filled (n+t) U)
    (p : Track X w Y) :
    ∃ V : Normal (n+t), Track U (w.map (up t)) V ∧ Copy Y V ∧
      V.2=up t Y.2 ∧ Tags (n:=n) (t:=t) V U := by
  induction p generalizing U with
  | nil => exact ⟨U,.nil _,x,b,by intro _ _; rfl⟩
  | @cons A B C l e _ ih =>
    obtain ⟨W,q,f,y,r,d⟩ := carry x b ok (.snoc .root e)
    have st : RealEdge (n+t) U W := by
      cases q with
      | snoc u h => cases u; exact h
    obtain ⟨V,v,g,a,m⟩ := ih y r f
    rw [List.map_cons,←r]
    exact ⟨V,.cons st v,g,a,fun j h => (m j h).trans (d j h)⟩

theorem framed_path (t : Nat) (ok : Filled n X) (blank : X.2=corner n)
    (p : Track X w (rowGoal n)) :
    Track (pad t X) (framed n t w) (rowGoal (n+t)) := by
  have hn : 0<n := by have a := ok.1.blank; unfold InBoard at a; omega
  obtain ⟨_,f,c,e⟩ := arrival t ok blank
  have g := arrival t (goal_full hn) rfl
  rw [pad_goal] at g
  obtain ⟨_,_,d,m⟩ := g
  obtain ⟨V,path,same,endpos,new⟩ := ride c e f p
  have final : V=crawl (rowGoal (n+t)) t := by
    refine Prod.ext ?_ (endpos.trans m.symm)
    funext j
    by_cases h : Regular n t j
    · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular h⟩
      exact (same i).trans (d i).symm
    exact (new j h).trans (crawl_tags X t t _ h)
  rw [final] at path
  have a := (turns (pad_full t ok blank) rfl (show t<n+t by omega)).1
  have z := (turns (goal_full (n:=n+t) (by omega)) rfl (show t<n+t by omega)).2
  exact (a.join path).join z

#print axioms framed_path
#print axioms framed_size
end MDPad

