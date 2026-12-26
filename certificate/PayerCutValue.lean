-- SPDX-License-Identifier: MIT
-- 单牌的势函数在过界边取同值。指定牌的表还收空格从外到内、再从内到外的两步。
import PayerCut
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut
variable {n m : Nat} {Z : Mask} {x y : Normal n} {p i : Number n}
  {s t : Slot n i} {a : Mark n} {f : XY → Nat} {u v w : XY}

def Stable (Z : Mask) (f : XY → Nat) :=
  ∀ {u v : XY},Adj u v → f v≤f u+(if Z u=Z v then 1 else 0)
def Works (Z : Mask) (u v : XY) :=
  ∃ f, Stable Z f ∧ md v u+f u≤f v

def loc {n : Nat} {i : Number n} (x : Slot n i) := x.1 ⟨i,by simp⟩

def bonus (Z : Mask) (w v z : XY) : Nat :=
  if Z z then 1 else if v=w then 0 else 2

theorem next_location (e : move n Z i s a t) :
    loc t=(if loc s=t.2 then s.2 else loc s) ∧ (loc s=t.2 ↔ a.1.1=some i) := by
  refine ⟨?_,e.1.2.2.2.2.2.2 ⟨i,by simp⟩⟩
  unfold loc
  rw [e.1.2.2.2.1]
  rfl

theorem external (mark : Z w=true) (e : move n Z i s a t) :
    bonus Z w (loc t) t.2 ≤ bonus Z w (loc s) s.2 + (if a.2 then 1 else 0) := by
  rw [e.2]
  have change := (next_location e).1
  by_cases inside : Z t.2=true
  · simp [across,bonus,inside]
    cases _h : Z s.2 <;> simp_all [across] <;> omega
  by_cases old : Z s.2=true
  · simp [across,bonus,inside,old]
    split <;> omega
  have ns : s.2≠w := fun e => old (e.symm ▸ mark)
  have nt : t.2≠w := fun e => inside (e.symm ▸ mark)
  by_cases lands : loc s=t.2
  · simp [bonus,inside,old,change,lands,ns,nt]
    omega
  simp [bonus,inside,old,change,lands]
  omega

theorem ordinary (lip : Stable Z f) (e : move n Z i s a t) :
    f (loc t)≤f (loc s)+(if a.2 then 0 else if a.1.1=some i then 1 else 0) := by
  obtain ⟨change,moved⟩ := next_location e
  by_cases eq : loc s=t.2
  · rw [change,if_pos eq,eq,if_pos (moved.mp eq),e.2]
    have near : Adj t.2 s.2 := by have := e.1.2.2.1;unfold Adj at *;omega
    by_cases test : Z s.2=Z t.2
    · simpa [across,test] using lip near
    simpa [across,test,Ne.symm test] using lip near
  rw [change,if_neg eq]
  exact Nat.le_add_right _ _

def combine {n : Nat} {i : Number n} (Z : Mask) (w : XY) (f : XY → Nat)
    (p : Number n) (s : Slot n i) :=
  f (loc s)+(if i=p then bonus Z w (loc s) s.2 else 0)

theorem step (p : Number n) (mark : Z w=true) (lip : Stable Z f) (e : move n Z i s a t) :
    combine Z w f p t≤combine Z w f p s+rate p i a := by
  have g := ordinary lip e
  have h := external mark e
  unfold combine rate
  by_cases b : i=p <;> cases eq : a.2 <;> simp only [b,eq,if_pos,if_neg,not_false_eq_true,
    Bool.false_eq_true] at * <;> omega

theorem path {l : List (Mark n)} (p : Number n) (mark : Z w=true) (lip : Stable Z f)
    (run : Charged (move n Z i) s l t) :
    combine Z w f p t≤combine Z w f p s+cost (rate p i) l := by
  induction run with
  | root => exact Nat.le_add_right _ _
  | @snoc l u v a _ e ih =>
    have h := step (f:=f) p mark lip e
    have cat : cost (rate p i) (l++[a])=cost (rate p i) l+rate p i a := by
      unfold OptimalSearch.cost
      rw [List.map_append]
      generalize l.map (rate p i)=r
      induction r with
      | nil => simp [total]
      | cons j r ih =>
        change j+total (r++[rate p i a]) = (j+total r)+rate p i a
        rw [Nat.add_assoc]
        exact congrArg (Nat.add j) ih
    omega

def Shielded (n : Nat) (Z : Mask) (p : Number n) (x : Normal n) :=
  Z (x.1 p)=true ∧ (rowGoal n).1 p≠x.1 p ∧ Z x.2=false ∧ Z (rowGoal n).2=false ∧
    ∀ i,Works Z (x.1 i) ((rowGoal n).1 i)

theorem price (h : Shielded n Z p x) (run : Walk (RealEdge n) x m (rowGoal n)) (i : Number n) :
    weight (rowGoal n) x i+(if i=p then 2 else 0)≤table n Z p x i := by
  obtain ⟨g,ok,_⟩ := account run Z p
  obtain ⟨l,path1,bill⟩ := (minimum_spec (P:=Feasible n Z p x i) ⟨_,ok i⟩).1
  obtain ⟨f,lip,low⟩ := h.2.2.2.2 i
  have cnt := path p h.1 lip path1
  rw [bill] at cnt
  obtain ⟨_,miss,start,stop,_⟩ := h
  unfold weight table
  by_cases ep : i=p
  · subst i
    simp only [combine,loc,project,bonus,start,stop,miss,if_pos,if_neg,
      Bool.false_eq_true,not_false_eq_true] at cnt ⊢
    omega
  simp only [combine,loc,project,if_neg ep] at cnt ⊢
  omega

theorem detects (h : Shielded n Z p x) (run : Walk (RealEdge n) x m (rowGoal n)) :
    score n x+2≤sum n Z p x := by
  have le := total_mono _ _ (labels n) (fun i _ => price h run i)
  rw [total_add,count_once (clean_labels n) (complete_labels n p) 2] at le
  exact le

theorem exact_cost (h : Shielded n Z p x) (run : Walk (RealEdge n) x (score n x+2) (rowGoal n)) :
    sum n Z p x=score n x+2 :=
  Nat.le_antisymm (sound run Z p) (detects h run)

#print axioms external
#print axioms ordinary
#print axioms step
#print axioms path
#print axioms detects
#print axioms exact_cost
end Geo.Cut
