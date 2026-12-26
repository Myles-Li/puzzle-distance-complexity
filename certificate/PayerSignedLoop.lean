-- SPDX-License-Identifier: MIT
-- 一个价签的正反两步若合价为负，在能回目标的地方重复它即可使代价任意低。
import PayerSignedReach
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n k : Nat} {P : List (Number n)} {x y : Normal n} {g : Offer n}
  {s t : View n P} {l : List (Face n)} {z : Face n}

abbrev Travel (P : List (Number n)) := Charged (ruleD n P)
abbrev finish (P : List (Number n)) := project P (rowGoal n)
def reverse (z : Face n) : Face n := (z.1,!z.2)

theorem invert (e : ruleD n P s z t) : ruleD n P t (reverse z) s := by
  obtain ⟨⟨ok,bound,edge,eq,d,tag,hit⟩,dir⟩ := e
  have proper : Proper n t.1 t.2 := by
    rw [eq]
    exact preserve (.step bound edge) ok
  refine ⟨⟨proper,ok.blank,?_,?_,?_,tag,?_⟩,?_⟩
  · unfold Adj at *;omega
  · rw [eq]
    funext i
    by_cases inT : s.1 i=t.2 <;> simp [scatter,inT,ok.apart i]
  · change z.1.2=vertical t.2 s.2
    rw [d]
    simp [vertical,ne_comm]
  · intro i
    change t.1 i=s.2 ↔ z.1.1=some i.val
    rw [←hit,eq]
    by_cases inT : s.1 i=t.2 <;> simp [scatter,inT,ok.apart i]
  change (!z.2)=direction t.2 s.2
  rw [dir,flip edge]

theorem retreat (p : Travel P s l t) : ∃ u,Travel P t u s := by
  induction p with
  | root => exact ⟨[],.root⟩
  | snoc _ e ih =>
    obtain ⟨u,q⟩ := ih
    exact ⟨_,Charged.cons (invert e) q⟩

theorem along (path : Walk (RealEdge n) x k y) (P : List (Number n)) :
    ∃ l,Travel P (project P x) l (project P y) := by
  induction path with
  | root => exact ⟨[],.root⟩
  | @snoc _ x y _ e ih =>
    obtain ⟨l,p⟩ := ih
    obtain ⟨a,act⟩ := simulate n x y e
    exact ⟨_,p.snoc (a:=(forget P a,direction x.2 y.2)) ⟨act P,rfl⟩⟩

theorem add_tot {A : Type} (f : A → Int) (l m : List A) :
    tot f (l++m)=tot f l+tot f m := by
  induction l with
  | nil => simp [tot]
  | cons a l ih => rw [List.cons_append,tot,ih,tot,Int.add_assoc]

def Nonnegative (g : Offer n) (q : Label n) :=
  0≤g.price (q,true)+g.price (q,false)

theorem bounded {v : Int} (best : Least x g v) {s t : View n g.pattern} {z : Face n}
    (go : ∃ l,Travel g.pattern (finish g.pattern) l s) (edge : ruleD n g.pattern s z t) :
    Nonnegative g z.1 := by
  obtain ⟨l,p⟩ := go
  obtain ⟨u,back⟩ := retreat p
  obtain ⟨m,start,rfl⟩ := best.1
  apply Classical.byContradiction
  intro bad
  have drop : g.price z+g.price (reverse z)≤-1 := by
    unfold Nonnegative at bad
    obtain ⟨a,b⟩ := z
    cases b <;> simp [reverse] at bad ⊢ <;> omega
  have debt (k : Nat) : ∃ w,Travel g.pattern s w s ∧ tot g.price w≤-(k:Int) := by
    induction k with
    | zero => exact ⟨[],.root,by simp [tot]⟩
    | succ k ih =>
      obtain ⟨w,h,small⟩ := ih
      exact ⟨_,Charged.cons edge (Charged.cons (invert edge) h),by rw [tot,tot];omega⟩
  let a := tot g.price l+tot g.price u
  obtain ⟨w,h,small⟩ := debt (a.natAbs+1)
  have low := best.2 _ (((start.join p).join h).join back)
  rw [add_tot,add_tot,add_tot] at low
  have bound : a≤(a.natAbs:Int) := Int.le_natAbs
  dsimp [a] at bound small
  omega

theorem supported {v : Int} (big : 2≤n) (best : Least x g v)
    (a : Full (Number n)) : Nonnegative g (forget g.pattern a) := by
  obtain ⟨i,d⟩ := a
  obtain ⟨s,t,k,path,e,_⟩ := round big i d
  exact bounded best (along path g.pattern) (project_step e g.pattern)

#print axioms invert
#print axioms bounded
#print axioms supported
end Geo.Drift
