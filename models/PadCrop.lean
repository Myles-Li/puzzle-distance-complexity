-- SPDX-License-Identifier: MIT
-- 把大盘任意轨迹投到旧数字。中段恰好用满旧牌位移预算时，
-- 每步均为旧牌下降步，矩形凸性排除空格借道补进的边框。
import PadRide
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 900000
variable {n t k N : Nat} {X : Normal n} {U V W : Normal (n+t)} {p : Pos}

def crop (n t : Nat) (U : Normal (n+t)) : Normal n :=
  (fun i => down t (U.1 (lift t i)), down t U.2)
def debt (n t : Nat) (U : Normal (n+t)) := Geo.score n (crop n t U)
def Good (n t : Nat) (U : Normal (n+t)) :=
  ∀ i, InBoard n ((crop n t U).1 i)

theorem copy_crop (h : Copy X U) : (crop n t U).1=X.1 := by
  funext i
  exact (congrArg (down t) (h i)).trans (down_up _ _)

theorem copy_debt (h : Copy X U) : debt n t U=Geo.score n X := by
  have e : Geo.weight (rowGoal n) (crop n t U)=Geo.weight (rowGoal n) X := by
    funext i; simp only [Geo.weight,copy_crop h]
  unfold debt Geo.score Geo.manhattan
  rw [e]

theorem copy_good (h : Copy X U) (a : Filled n X) : Good n t U := by
  intro i; rw [copy_crop h]; exact a.1.labeled i

theorem down_inj {a b : Pos} (p : down t a=down t b) : a=b := by
  have h := congrArg (up t) p
  simpa only [up_down] using h

theorem inside_drop {a b c : Pos} (x : InBoard n a) (y : InBoard n c)
    (e : Adj a b) (drop : Geo.md c b+1=Geo.md c a) :
    InBoard n b := by
  unfold InBoard at x y ⊢
  unfold Adj at e
  unfold Geo.md at drop
  omega

def Drop (n t : Nat) (U V : Normal (n+t)) :=
  ∃ i : Number n, U.1 (lift t i)=V.2 ∧
    Geo.md (cell n i) (down t U.2)+1=Geo.md (cell n i) (down t V.2)

theorem balance (n t : Nat) {U V : Normal (n+t)} (e : RealEdge (n+t) U V) :
    debt n t U≤debt n t V+1 ∧ (debt n t U=debt n t V+1 → Drop n t U V) := by
  obtain ⟨ok,_,near,move,_⟩ := e
  let F := Geo.weight (rowGoal n) (crop n t U)
  let G := Geo.weight (rowGoal n) (crop n t V)
  have fix (j : Number n) (miss : U.1 (lift t j)≠V.2) : F j=G j := by
    simp only [F,G,Geo.weight,crop,move,scatter,if_neg miss]
  change total ((Geo.labels n).map F)≤total ((Geo.labels n).map G)+1 ∧
    (total ((Geo.labels n).map F)=total ((Geo.labels n).map G)+1 → _)
  by_cases moved : ∃ i : Number n, U.1 (lift t i)=V.2
  · obtain ⟨i,h⟩ := moved
    have book := Belt.transfer F G (Geo.labels n) (Geo.clean_labels n) i
      (Geo.complete_labels n i) (fun j ne => fix j (fun eq =>
        ne (lift_inj _ _ (ok.unique _ _ (eq.trans h.symm)))))
    have a : F i=Geo.md (cell n i) (down t V.2) := by
      simp only [F,Geo.weight,rowGoal,crop,h]
    have b : G i=Geo.md (cell n i) (down t U.2) := by
      simp only [G,Geo.weight,rowGoal,crop,move,scatter,if_pos h]
    have step : F i≤G i+1 := by
      rw [a,b]
      simp only [Adj,down,Geo.md] at near ⊢
      omega
    exact ⟨by omega,fun _ => ⟨i,h,by omega⟩⟩
  have eq : F=G := by
    funext j
    exact fix j (fun h => moved ⟨j,h⟩)
  rw [eq]
  exact ⟨by omega,fun _ => by omega⟩

theorem crop_edge (inside : Good n t U) (e : RealEdge (n+t) U V) (paid : Drop n t U V) :
    RealEdge n (crop n t U) (crop n t V) ∧ Good n t V := by
  obtain ⟨ok,_,near,move,_⟩ := e
  obtain ⟨i,hit,dec⟩ := paid
  have old : InBoard n (down t V.2) := by rw [←hit]; exact inside i
  have near' : Adj (down t V.2) (down t U.2) := by
    simp only [Adj,down] at near ⊢; omega
  have a := inside_drop old (cell_inside n i).1 near' dec
  have step : RealEdge n (crop n t U) (crop n t V) := by
    refine ⟨⟨a,inside,fun j eq => ok.apart _ (down_inj eq),
      fun j k eq => lift_inj _ _ (ok.unique _ _ (down_inj eq))⟩,old,?_,?_,i,congrArg (down t) hit⟩
    · simp only [Adj,crop,down] at near ⊢; omega
    funext j
    by_cases eq : U.1 (lift t j)=V.2
    · simp [crop,move,scatter,eq]
    have ne : down t (U.1 (lift t j))≠down t V.2 := mt down_inj eq
    simp [crop,move,scatter,eq,ne]
  exact ⟨step,(edge_rev step).1.labeled⟩

theorem accounts (n t : Nat) {U V : Normal (n+t)}
    (w : Walk (RealEdge (n+t)) U k V) : debt n t U≤debt n t V+k ∧
    (Good n t U → debt n t U=debt n t V+k →
      Walk (RealEdge n) (crop n t U) k (crop n t V) ∧ Good n t V) := by
  induction w with
  | root => exact ⟨Nat.le_refl _,fun h _ => ⟨.root,h⟩⟩
  | snoc _ e ih =>
    obtain ⟨low,paid⟩ := balance n t e
    obtain ⟨bound,pre⟩ := ih
    refine ⟨by omega,?_⟩
    intro good eq
    obtain ⟨p,a⟩ := pre good (by omega)
    obtain ⟨s,b⟩ := crop_edge a e (paid (by omega))
    exact ⟨.snoc p s,b⟩

theorem ends {A B : Normal n} (h : Walk (RealEdge n) A k B) (pos : 0<k) :
    InBoard n A.2 ∧ InBoard n B.2 := by
  induction h with
  | root => contradiction
  | @snoc i Y Z p e ih =>
    refine ⟨?_,e.2.1⟩
    by_cases h : i=0
    · subst i; cases p; exact e.1.blank
    exact (ih (by omega)).1

#print axioms accounts
#print axioms ends
end MDPad
