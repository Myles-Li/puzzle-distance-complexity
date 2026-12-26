/-
SPDX-License-Identifier: MIT
有限状态族的精确计数。等式表示具体的双射。后续只使用不交并、
单射像和逐点等价三项操作，避免引入任何关于真实滑块图大小的假设。
-/
import TinyEight
namespace Geo.Basin.Tiny
set_option maxHeartbeats 420000
variable {X Y : Type} {P Q : X → Prop} {m n : Nat}

def Count (P : X → Prop) (n : Nat) :=
  ∃ f : Fin n → X, (∀ i j, f i=f j → i=j) ∧ (∀ x, P x ↔ ∃ i, f i=x)

theorem Count.none (h : ∀ x, ¬P x) : Count P 0 := by
  exact ⟨fun i => False.elim (Nat.not_lt_zero _ i.isLt),fun i => False.elim (Nat.not_lt_zero _ i.isLt),
    fun x => ⟨fun p => False.elim (h _ p),fun ⟨i,_⟩ => False.elim (Nat.not_lt_zero _ i.isLt)⟩⟩

theorem Count.single (x : X) : Count (fun y => y=x) 1 := by
  refine ⟨fun _ => x,fun i j _ => Fin.ext ?_,fun y => ⟨fun p => ⟨0,p.symm⟩,fun ⟨_,eq⟩ => eq.symm⟩⟩
  omega

theorem Count.matching (c : Count P n) (h : ∀ x, Q x ↔ P x) : Count Q n := by
  obtain ⟨f,i,e⟩ := c
  exact ⟨f,i,fun x => (h x).trans (e x)⟩

theorem Count.map (c : Count P n) (f : X → Y) (inj : ∀ a b, P a → P b → f a=f b → a=b) :
    Count (fun y => ∃ x, P x ∧ f x=y) n := by
  obtain ⟨g,i,e⟩ := c
  have h (j) := (e (g j)).2 ⟨j,rfl⟩
  refine ⟨fun j => f (g j),fun a b eq => i a b (inj _ _ (h a) (h b) eq),fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,p,rfl⟩
    obtain ⟨j,rfl⟩ := (e x).1 p
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,h j,rfl⟩

theorem Count.union (a : Count P m) (b : Count Q n) (sep : ∀ x, P x → Q x → False) :
    Count (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨f,u,e⟩ := a
  obtain ⟨g,v,l⟩ := b
  let h := fun i : Fin (m+n) =>
    if t : i.val<m then f ⟨i.val,t⟩ else g ⟨i.val-m,by omega⟩
  have apart (i j) (same : f i=g j) : False :=
    sep (f i) ((e _).2 ⟨i,rfl⟩) ((l _).2 ⟨j,same.symm⟩)
  refine ⟨h,?_,fun x => ⟨?_,?_⟩⟩
  · intro i j same
    dsimp only [h] at same
    split at same <;> split at same
    · have t := congrArg Fin.val (u _ _ same)
      exact Fin.ext t
    · exact False.elim (apart _ _ same)
    · exact False.elim (apart _ _ same.symm)
    have t := congrArg Fin.val (v _ _ same)
    change i.val-m=j.val-m at t
    omega
  · rintro (p|q)
    · obtain ⟨i,rfl⟩ := (e _).1 p
      exact ⟨⟨i.val,by omega⟩,by simp [h,i.isLt]⟩
    obtain ⟨i,rfl⟩ := (l _).1 q
    refine ⟨⟨m+i.val,by omega⟩,?_⟩
    simp [h,show ¬m+i.val<m by omega,show m+i.val-m=i.val by omega]
  rintro ⟨i,rfl⟩
  dsimp only [h]
  split
  · exact .inl ((e _).2 ⟨_,rfl⟩)
  exact .inr ((l _).2 ⟨_,rfl⟩)

#print axioms Count.union
end Geo.Basin.Tiny
