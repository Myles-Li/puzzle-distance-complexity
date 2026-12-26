-- SPDX-License-Identifier: MIT
import TileSpec
/-!
直线段内部的所有单位边相连。压缩证明仅列拐点。
-/
namespace Tiles
open TileCharge Coarse

abbrev EdgeSet := Cell → Cell → Prop

def Covered (p q t : Cell) : Prop :=
  min p.1 q.1 ≤ t.1 ∧ t.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ t.2 ∧ t.2 ≤ max p.2 q.2
instance (p q t : Cell) : Decidable (Covered p q t) := by unfold Covered; infer_instance
instance (p : Cell) : Decidable (Local p) := by unfold Local; infer_instance
instance (p : Cell) : Decidable (Indoor p) := by unfold Indoor; infer_instance
instance (p q : Cell) : Decidable (Adj p q) := by unfold Adj; infer_instance

def Segment (p q : Cell) : EdgeSet := fun x y => Covered p q x ∧ Covered p q y ∧ Adj x y
instance (p q x y : Cell) : Decidable (Segment p q x y) := by unfold Segment; infer_instance

def Bar (p q : Cell) := p ≠ q ∧ (p.1=q.1 ∨ p.2=q.2)
instance (p q : Cell) : Decidable (Bar p q) := by unfold Bar; infer_instance

def rank (p : Cell) := p.1+p.2
def mark (p q : Cell) (i : Int) : Cell :=
  if p.1=q.1 then (p.1,i-p.1) else (i-p.2,p.2)
def lo (p q : Cell) := min (rank p) (rank q)
def hi (p q : Cell) := max (rank p) (rank q)

variable {p q x y z : Cell} {i j : Int} {F : EdgeSet}

theorem covers_self (p q : Cell) : Covered p q p ∧ Covered p q q := by
  unfold Covered; omega

theorem Covered.localize (h : Covered p q x) (a : Local p) (b : Local q) : Local x := by
  unfold Local at *
  unfold Covered at h
  omega

theorem Bar.wide (h : Bar p q) : lo p q < hi p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨u,v⟩
  simp [Bar,lo,hi,rank] at *
  omega

theorem Bar.hit (h : Bar p q) (c : Covered p q x) :
    mark p q (rank x) = x ∧ lo p q ≤ rank x ∧ rank x ≤ hi p q := by
  rcases x with ⟨a,b⟩
  have hz := h.2
  simp only [rank,lo,hi,Covered,mark] at c ⊢
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem Bar.between (h : Bar p q) (li : lo p q ≤ i) (ui : i ≤ hi p q) :
    Covered p q (mark p q i) := by
  have hz := h.2
  unfold lo rank at li
  unfold hi rank at ui
  unfold mark
  split <;> simp only [Covered] <;> omega

theorem rank_mark (p q : Cell) (i : Int) : rank (mark p q i) = i := by
  unfold mark
  split <;> simp only [rank] <;> omega

theorem Bar.unit (h : Bar p q) (li : lo p q ≤ i) (ui : i < hi p q) :
    Segment p q (mark p q i) (mark p q (i+1)) := by
  refine ⟨h.between li (by omega),h.between (by omega) (by omega),?_⟩
  unfold mark
  split <;> simp only [Adj,true_and] <;> omega

theorem Segment.flip (h : Segment p q x y) : Segment p q y x := by
  refine ⟨h.2.1,h.1,?_⟩
  have e := h.2.2
  unfold Adj at *
  omega

def Coherent (W : EdgeSet) (Free : Cell → Prop) (F : EdgeSet) :=
  (∀ p q, W p q → F p q → F q p) ∧
  ∀ p q r, Free p → W p q → W p r → F p q → F p r

def Uniform (W : EdgeSet) (F : EdgeSet) :=
  ∀ p q x y, W p q → W x y → F p q → F x y

theorem Coherent.sub {W V : EdgeSet} {U : Cell → Prop} (h : Coherent W U F)
    (sub : ∀ x y, V x y → W x y) : Coherent V U F :=
  ⟨fun x y m => h.1 x y (sub x y m),
    fun x y z u m n => h.2 x y z u (sub x y m) (sub x z n)⟩

def Marks (p q : Cell) (F : EdgeSet) (i : Int) :=
  F (mark p q i) (mark p q (i+1))

variable {U : Cell → Prop}

def Safe (p q : Cell) (U : Cell → Prop) :=
  ∀ x, Covered p q x → x≠p → x≠q → U x

theorem Safe.inside (safe : Safe p q U) (h : Bar p q)
    (a : lo p q < i) (b : i < hi p q) : U (mark p q i) := by
  apply safe _ (h.between (by omega) (by omega))
  all_goals
    intro eq
    have r := rank_mark p q i
    rw [eq] at r
    unfold lo at a
    unfold hi at b
    omega

theorem Safe.step (safe : Safe p q U) (h : Bar p q) (co : Coherent (Segment p q) U F)
    (a : lo p q ≤ i) (b : i+1 < hi p q) :
    Marks p q F i ↔ Marks p q F (i+1) := by
  have left := h.unit a (by omega)
  have right := h.unit (i:=i+1) (by omega) b
  have ok := safe.inside h (by omega) b
  exact ⟨fun f => co.2 _ _ _ ok left.flip right (co.1 _ _ left f),
    fun f => co.1 _ _ left.flip (co.2 _ _ _ ok right left.flip f)⟩

theorem Safe.run (safe : Safe p q U) (h : Bar p q) (co : Coherent (Segment p q) U F)
    (a : lo p q ≤ i) (b : i < hi p q) : Marks p q F i ↔ Marks p q F (lo p q) := by
  suffices H : ∀ m : Nat, ∀ z, lo p q ≤ z → z < hi p q → z ≤ lo p q + m →
      (Marks p q F z ↔ Marks p q F (lo p q)) from H (i-lo p q).natAbs i a b (by omega)
  intro m
  induction m with
  | zero =>
    intro z l _ e
    rw [show z=lo p q by omega]
  | succ m ih =>
    intro z l u e
    by_cases e' : z=lo p q
    · rw [e']
    have step := safe.step h co (i:=z-1) (by omega) (by omega)
    rw [show z-1+1=z by omega] at step
    exact step.symm.trans (ih (z-1) (by omega) (by omega) (by omega))

theorem Safe.convert (safe : Safe p q U) (h : Bar p q) (co : Coherent (Segment p q) U F)
    (e : Segment p q x y) : F x y ↔ Marks p q F (lo p q) := by
  have ok : ∀ a b, Segment p q a b → rank a + 1 = rank b → (F a b ↔ Marks p q F (lo p q)) := by
    intro a b z eq
    obtain ⟨ax,al,_⟩ := h.hit z.1
    obtain ⟨bx,_,bu⟩ := h.hit z.2.1
    have H := safe.run h co al (by omega)
    unfold Marks at H
    rw [ax,eq,bx] at H
    exact H
  have ord : rank x + 1 = rank y ∨ rank y + 1 = rank x := by
    have e' := e.2.2
    unfold rank
    unfold Adj at e'
    omega
  rcases ord with eq|eq
  · exact ok _ _ e eq
  · exact (Iff.intro (co.1 _ _ e) (co.1 _ _ e.flip)).trans (ok _ _ e.flip eq)

theorem Safe.uniform (safe : Safe p q U) (h : Bar p q) (co : Coherent (Segment p q) U F) :
    Uniform (Segment p q) F :=
  fun _ _ _ _ e z f => (safe.convert h co z).mpr ((safe.convert h co e).mp f)

theorem Bar.ends (h : Bar p q) :
    (∃ x, Segment p q p x) ∧ (∃ y, Segment p q q y) := by
  have e : ∀ t, Covered p q t → ∃ y, Segment p q t y := by
    intro t c
    obtain ⟨ht,a,b⟩ := h.hit c
    by_cases lt : rank t < hi p q
    · have H := h.unit a lt
      rw [ht] at H
      exact ⟨_,H⟩
    · have ne := h.wide
      have H := (h.unit (i:=rank t-1) (by omega) (by omega)).flip
      rw [show rank t-1+1=rank t by omega,ht] at H
      exact ⟨_,H⟩
  exact ⟨e _ (covers_self _ _).1, e _ (covers_self _ _).2⟩

end Tiles

