-- SPDX-License-Identifier: MIT
-- 验证任意多个图 9(b) 在同一张图上同时工作。先证明局部闭圈的必要条件，
-- 再沿主圈及三个逆行位置证明充分性。无需求解哈密顿环。
import BosboomBase
namespace Bosboom
open ArcNet Marked DirectedTRVB Three Main Node
variable {X C : Type} (o : Order X C) (F : Formula X C) (x : X → Bool)

def state (v : Node X C) : Node X C :=
  target (base o) (v,signal F x v)

theorem step_var (m : X) :
    state o F x (main (var m)) = main (o.next (var m)) := rfl

theorem step_seg (j : C) (i : Three) :
    state o F x (main (seg j i)) =
    if x (F j i) then aux j (pred i) else main (o.next (seg j i)) := by
  simp only [state,target,base,signal]
  cases x (F j i) <;> rfl

theorem step_aux (j : C) (i : Three) :
    state o F x (aux j i) =
    if x (F j i) then main (o.next (seg j i)) else aux j (pred i) := by
  simp only [state,target,base,signal]
  cases x (F j i) <;> rfl

variable {o F x}

theorem uniform (h : Linked (base o) (choice F x)) (P : Node X C → Prop)
    (cl : ∀ v, P v → P (state o F x v)) (u v : Node X C) (hu : P u) : P v := by
  apply h P _ u v hu
  intro e he hp
  obtain ⟨w,i⟩ := e
  have hi : i = signal F x w := (beq_iff_eq _ _).mp he
  subst i
  exact cl w hp

-- 全假时辅助三圈与大圈脱离。
theorem none_bad (h : Linked (base o) (choice F x)) (j : C)
    (ha : x (F j a) = false) (hb : x (F j b) = false) (hc : x (F j c) = false) :
    False := by
  let P := fun v : Node X C => ∃ i, v = aux j i
  have cl : ∀ v, P v → P (state o F x v) := by
    rintro v ⟨i,rfl⟩
    exact ⟨pred i,by cases i <;> simp [step_aux,ha,hb,hc]⟩
  obtain ⟨_,he⟩ := uniform h P cl (aux j a) (main (seg j a)) ⟨a,rfl⟩
  contradiction

-- 选中主圈上相邻两处时，后一入口与前一左点构成独立二圈。
theorem adjacent_bad (h : Linked (base o) (choice F x)) (j : C) (t i : Three)
    (ni : o.next (seg j t) = seg j i) (pi : pred i = t)
    (ht : x (F j t) = true) (hi : x (F j i) = true) : False := by
  let P := fun v : Node X C => v = main (seg j i) ∨ v = aux j t
  have cl : ∀ v, P v → P (state o F x v) := by
    rintro v (rfl|rfl)
    · exact Or.inr (by simp [step_seg,hi,pi])
    · exact Or.inl (by simp [step_aux,ht,ni])
  have bad := uniform h P cl (aux j t) (aux j (pred t)) (Or.inr rfl)
  cases t <;> simp [P,pred] at bad

-- 仅第一、三处真时，第二、三入口和两个左点闭成四圈。
theorem skip_bad (h : Linked (base o) (choice F x)) (j : C)
    (ha : x (F j a) = true) (hb : x (F j b) = false) (hc : x (F j c) = true) :
    False := by
  let P := fun v : Node X C =>
    v = main (seg j b) ∨ v = main (seg j c) ∨ v = aux j b ∨ v = aux j a
  have cl : ∀ v, P v → P (state o F x v) := by
    rintro v (rfl|rfl|rfl|rfl)
    · exact Or.inr (Or.inl (by simp [step_seg,hb,o.bc]))
    · exact Or.inr (Or.inr (Or.inl (by simp [step_seg,hc,pred])))
    · exact Or.inr (Or.inr (Or.inr (by simp [step_aux,hb,pred])))
    · exact Or.inl (by simp [step_aux,ha,o.ab])
  have bad := uniform h P cl (main (seg j b)) (aux j c) (Or.inl rfl)
  simp [P] at bad

theorem exact_one (h : Linked (base o) (choice F x)) : Sat F x := by
  intro j
  cases ha : x (F j a) <;> cases hb : x (F j b) <;> cases hc : x (F j c)
  · exact False.elim (none_bad h j ha hb hc)
  · decide
  · decide
  · exact False.elim (adjacent_bad h j b c (o.bc j) rfl hb hc)
  · decide
  · exact False.elim (skip_bad h j ha hb hc)
  · exact False.elim (adjacent_bad h j a b (o.ab j) rfl ha hb)
  · exact False.elim (adjacent_bad h j a b (o.ab j) rfl ha hb)

theorem locate (sat : Sat F x) (j : C) :
    ∃ i, x (F j i) = true ∧ x (F j (pred i)) = false ∧ x (F j (pred (pred i))) = false := by
  have h := sat j
  cases ha : x (F j a) <;> cases hb : x (F j b) <;> cases hc : x (F j c) <;>
    simp [E,ha,hb,hc] at h
  · exact ⟨c,hc,hb,ha⟩
  · exact ⟨b,hb,ha,hc⟩
  · exact ⟨a,ha,hc,hb⟩

theorem cyclic3 (i : Three) : pred (pred (pred i)) = i := by cases i <;> rfl

theorem exhaustive (i t : Three) : t = i ∨ t = pred i ∨ t = pred (pred i) := by
  cases i <;> cases t <;> simp [pred]

theorem linked (o : Order X C) (sat : Sat F x) : Linked (base o) (choice F x) := by
  intro P cl u v hu
  have step (z : Node X C) : P z → P (state o F x z) :=
    cl (z,signal F x z) (by simp [choice])
  have lap (j : C) : ∃ i,
      (P (main (seg j i)) → P (aux j (pred i))) ∧
      (P (aux j (pred i)) → P (aux j (pred (pred i)))) ∧
      (P (aux j (pred (pred i))) → P (aux j i)) ∧
      (P (aux j i) → P (main (o.next (seg j i)))) ∧
      (∀ t, t ≠ i → P (main (seg j t)) → P (main (o.next (seg j t)))) := by
    obtain ⟨i,hi,hp,hpp⟩ := locate sat j
    refine ⟨i,?_,?_,?_,?_,?_⟩
    · simpa [step_seg,hi] using step (main (seg j i))
    · simpa [step_aux,hp] using step (aux j (pred i))
    · simpa [step_aux,hpp,cyclic3] using step (aux j (pred (pred i)))
    · simpa [step_aux,hi] using step (aux j i)
    · intro t ne
      rcases (exhaustive i t).resolve_left ne with rfl | rfl
      · simpa [step_seg,hp] using step (main (seg j (pred i)))
      · simpa [step_seg,hpp] using step (main (seg j (pred (pred i))))
  have spine (z : Main X C) : P (main z) → P (main (o.next z)) := by
    cases z with
    | var m => exact step (main (var m))
    | seg j t =>
      obtain ⟨i,s,a,b,c,u⟩ := lap j
      by_cases eq : t = i
      · subst t
        exact fun h => c (b (a (s h)))
      · exact u t eq
  have all (z w : Main X C) : P (main z) → P (main w) :=
    propagate (P := fun n => P (main n)) spine (o.reach z w)
  have mainAll (y : Main X C) : P (main y) := by
    cases u with
    | main z => exact all z y hu
    | aux j t =>
      obtain ⟨i,_,s1,s2,s3,_⟩ := lap j
      apply all (o.next (seg j i)) y
      rcases exhaustive i t with rfl | rfl | rfl
      · exact s3 hu
      · exact s3 (s2 (s1 hu))
      · exact s3 (s2 hu)
  cases v with
  | main y => exact mainAll y
  | aux j t =>
    obtain ⟨i,s0,s1,s2,_,_⟩ := lap j
    have start := s0 (mainAll _)
    rcases exhaustive i t with rfl | rfl | rfl
    · exact s2 (s1 start)
    · exact start
    · exact s1 start

theorem completeness (o : Order X C) (cs : Enum C) (sat : Sat F x) :
    Full (base o) (choice F x) ∧ Good (choice F x) (constraints F cs) :=
  ⟨⟨chosen_out F x,chosen_in o F x,linked o sat⟩,(rules F cs _).mpr (chosen_good F x)⟩

theorem soundness {cs : Enum C} {k : Arc (Node X C) → Bool}
    (h : Full (base o) k) (good : Good k (constraints F cs)) : Sat F (decode k) := by
  apply exact_one (o := o)
  rw [restored h ((rules F cs k).mp good)]
  exact h.linked

end Bosboom

