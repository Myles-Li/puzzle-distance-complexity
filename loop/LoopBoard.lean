-- 输入盘按格子的原始标签 p 索引，P p 是该牌在盘上的实际位置。
-- Reaches 从复原盘出发，Solves 从打乱盘出发，两者的字逐步取逆。
import LoopWalk
namespace LoopLock
open Step

abbrev Board := Cell → Cell

def inside (n : Int) (p : Cell) : Prop :=
  (0 ≤ p.1 ∧ p.1<n) ∧ (0 ≤ p.2 ∧ p.2<n)

def canon (n : Int) (p : Cell) : Cell := (p.1%n,p.2%n)

def Reaches (n : Int) (P : Board) (w : Word) : Prop :=
  ∀ p, inside n p → canon n (run n p w) = P p

def Solves (n : Int) (P : Board) (w : Word) : Prop :=
  ∀ p, inside n p → canon n (run n (P p) w) = p

structure BoardPerm (n : Int) (P : Board) : Prop where
  valid : ∀ p, inside n p → inside n (P p)
  inj : ∀ p q, inside n p → inside n q → P p=P q → p=q
  surj : ∀ q, inside n q → ∃ p, inside n p ∧ P p=q

def target (n : Int) (x : Int → Int → Int) (p : Cell) : List Int → Cell
  | [] => canon n p
  | r::rs => if p.1%n=(r-x r p.2)%n then canon n (r-x r (p.2+1),p.2+1)
             else target n x p rs

def puzzle (n : Int) (rows : List Int) (x : Int → Int → Int) : Board :=
  fun p => target n x p rows

theorem canon_inside {n : Int} (hn : 0 < n) (p : Cell) : inside n (canon n p) := by
  have h : n ≠ 0 := by omega
  exact ⟨⟨Int.emod_nonneg _ h,Int.emod_lt_of_pos _ hn⟩,
    ⟨Int.emod_nonneg _ h,Int.emod_lt_of_pos _ hn⟩⟩

theorem canon_eq {n : Int} {p : Cell} (h : inside n p) : canon n p = p := by
  rw [canon,Int.emod_eq_of_lt h.1.1 h.1.2,Int.emod_eq_of_lt h.2.1 h.2.2]

theorem canon_same {n : Int} {p q : Cell} : canon n p = canon n q ↔ same n p q := by
  simp [canon,same]

theorem canon_idem (n : Int) (p : Cell) : canon n (canon n p)=canon n p := by
  simp [canon,Int.emod_emod]

theorem act_same {n : Int} {p q : Cell} (h : same n p q) (s : Step) :
    same n (act n s p) (act n s q) := by
  cases s with
  | H r d =>
    simp only [act,same,h.1]
    split
    · exact ⟨True.intro,add_congr h.2 _⟩
    · exact ⟨True.intro,h.2⟩
  | V j d =>
    simp only [act,same,h.2]
    split
    · exact ⟨add_congr h.1 _,True.intro⟩
    · exact ⟨h.1,True.intro⟩

theorem run_same {n : Int} {p q : Cell} (h : same n p q) (w : Word) :
    same n (run n p w) (run n q w) := by
  induction w generalizing p q with
  | nil => exact h
  | cons s _ ih => exact ih (act_same h s)

theorem run_canon (n : Int) (p : Cell) (w : Word) :
    canon n (run n (canon n p) w) = canon n (run n p w) :=
  canon_same.mpr (run_same (canon_same.mp (canon_idem n p)) w)

theorem periodic.byMod {n a b : Int} {f : Int → Int} (h : periodic n f)
    (eq : a%n=b%n) : f a=f b := by
  rw [←h a,←h b,eq]

theorem target_same {n : Int} {x : Int → Int → Int} (per : ∀ r, periodic n (x r))
    {p q : Cell} (h : same n p q) (rows : List Int) :
    target n x p rows = target n x q rows := by
  induction rows with
  | nil => exact canon_same.mpr h
  | cons r rows ih =>
    rw [target,target,h.1,(per r).byMod h.2,ih]
    split
    · apply canon_same.mpr
      have t := add_congr h.2 1
      rw [(per r).byMod t]
      exact ⟨rfl,t⟩
    · rfl

theorem target_ring {n r : Int} {x : Int → Int → Int} {rows : List Int}
    (sep : separate n rows x) (hr : r ∈ rows) (c : Int) :
    target n x (r-x r c,c) rows = canon n (r-x r (c+1),c+1) := by
  induction rows with
  | nil => simp at hr
  | cons i rows ih =>
    by_cases e : r=i
    · subst i; simp [target]
    · have ne := sep r i hr (List.mem_cons_self _ _) e c
      have tail : separate n rows x := by
        exact fun u v hu hv =>
          sep u v (List.mem_cons.mpr (Or.inr hu)) (List.mem_cons.mpr (Or.inr hv))
      rw [target,if_neg ne]
      exact ih tail ((List.mem_cons.mp hr).resolve_left e)

theorem target_fixed {n p c : Int} {x : Int → Int → Int} {rows : List Int}
    (outside : ∀ r, r ∈ rows → p%n ≠ (r-x r c)%n) :
    target n x (p,c) rows = canon n (p,c) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [target,if_neg (outside r (List.mem_cons_self _ _))]
    exact ih (fun i hi => outside _ (List.mem_cons.mpr (Or.inr hi)))

theorem reaches_iff {n : Int} {x : Int → Int → Int} {rows : List Int} {w : Word}
    (hn : 0 < n) (per : ∀ r, periodic n (x r)) (sep : separate n rows x) :
    Reaches n (puzzle n rows x) w ↔ Realizes n rows x w := by
  constructor
  · intro h
    have all : ∀ p, canon n (run n p w) = target n x p rows := by
      intro p
      rw [←run_canon n p w,h _ (canon_inside hn p)]
      exact target_same per (canon_same.mp (canon_idem n p)) rows
    constructor
    · intro r hr c
      exact canon_same.mp ((all _).trans (target_ring sep hr c))
    · intro p c outside
      exact canon_same.mp ((all _).trans (target_fixed outside))
  · intro done
    rintro ⟨p,c⟩ _
    by_cases m : ∃ r, r ∈ rows ∧ p%n=(r-x r c)%n
    · obtain ⟨r,hr,e⟩ := m
      have he : same n (p,c) (r-x r c,c) := ⟨e,rfl⟩
      rw [puzzle,target_same per he,canon_same.mpr (run_same he w),
          target_ring sep hr c]
      exact canon_same.mpr (done.ring r hr c)
    · have outside : ∀ r, r ∈ rows → p%n ≠ (r-x r c)%n :=
        fun r hr e => m ⟨r,hr,e⟩
      rw [puzzle,target_fixed outside]
      exact canon_same.mpr (done.fixed p c outside)

#print axioms reaches_iff
end LoopLock

namespace LoopLock
open Step

def reverseStep : Step → Step
  | H i d => H i (!d)
  | V j d => V j (!d)

def undo : Word → Word
  | [] => []
  | s::w => undo w ++ [reverseStep s]

theorem step_inverse (n : Int) (p : Cell) (s : Step) :
    act n (reverseStep s) (act n s p) = p := by
  cases s with
  | H i d =>
    cases d <;> by_cases h : p.1%n=i%n <;> simp [act,reverseStep,unit,h,Int.add_assoc]
  | V j d =>
    cases d <;> by_cases h : p.2%n=j%n <;> simp [act,reverseStep,unit,h,Int.add_assoc]

theorem undo_len (w : Word) : (undo w).length=w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [undo,ih]

theorem undo_append (u v : Word) : undo (u++v) = undo v ++ undo u := by
  induction u with
  | nil => simp [undo]
  | cons s u ih => simp [undo,ih,List.append_assoc]

theorem undo_undo (w : Word) : undo (undo w)=w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [undo,undo_append,ih]
    cases s <;> simp [undo,reverseStep]

theorem undo_run (n : Int) (p : Cell) (w : Word) :
    run n (run n p w) (undo w) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [run,undo,run_append,ih,run,run,step_inverse]

theorem Legal.undo_legal {n : Int} {w : Word} (a : Legal n w) : Legal n (undo w) := by
  induction w with
  | nil => exact a
  | cons s w ih =>
    have t : Legal n w := ⟨fun i d h => a.row i d (List.mem_cons.mpr (Or.inr h)),
      fun j d h => a.col j d (List.mem_cons.mpr (Or.inr h))⟩
    apply (ih t).append
    cases s with
    | H i d =>
      refine ⟨?_,by simp [reverseStep]⟩
      intro j b h
      simp [reverseStep] at h
      rw [h.1]
      exact a.row i d (List.mem_cons_self _ _)
    | V j d =>
      refine ⟨by simp [validRows,reverseStep],?_⟩
      intro i b h
      simp [reverseStep] at h
      rw [h.1]
      exact a.col j d (List.mem_cons_self _ _)

theorem Reaches.perm {n : Int} {P : Board} {w : Word} (h : Reaches n P w) (hn : 0 < n) :
    BoardPerm n P := by
  constructor
  · intro p hp
    rw [←h p hp]
    exact canon_inside hn _
  · intro p q hp hq e
    rw [←h p hp,←h q hq] at e
    have t := canon_same.mpr (run_rev (canon_same.mp e))
    rw [canon_eq hp,canon_eq hq] at t
    exact t
  · intro q hq
    let p := run n q (undo w)
    refine ⟨canon n p,canon_inside hn p,?_⟩
    rw [←h _ (canon_inside hn p),run_canon]
    have e := undo_run n q (undo w)
    rw [undo_undo] at e
    rw [show run n p w=q from e,canon_eq hq]

theorem Reaches.solve {n : Int} {P : Board} {w : Word} (h : Reaches n P w) :
    Solves n P (undo w) := by
  intro p hp
  rw [←h p hp,run_canon,undo_run,canon_eq hp]

theorem Solves.reach {n : Int} {P : Board} {w : Word} (h : Solves n P w)
    (valid : BoardPerm n P) : Reaches n P (undo w) := by
  intro p hp
  have e := run_canon n (run n (P p) w) (undo w)
  rw [h _ hp,undo_run,canon_eq (valid.valid p hp)] at e
  exact e

#print axioms Reaches.perm
#print axioms Reaches.solve
#print axioms Solves.reach
end LoopLock
