-- SPDX-License-Identifier: MIT
-- 将各个角空格子盘放到同一阶梯环。每个子盘只替换属于它自己的数字。
import StairLift
import StairSilent
import StairBare
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
set_option maxHeartbeats 1000000
variable {k N r : Nat} {n : Fin k → Nat} {A U : Normal N}

abbrev Puzzles (n : Fin k → Nat) := (i : Fin k) → Normal (n i)

structure Legal (X : Puzzles n) : Prop where
  full : ∀ i, Filled (n i) (X i)
  blank : ∀ i, (X i).2=corner (n i)
  short : ∀ i j, Geo.weight (rowGoal (n i)) (X i) j≤2

namespace Ring
variable {X : Puzzles n} {l : List (Fin k)} {i j : Fin k} {R : Ring n N r}

def pack (R : Ring n N r) (X : Puzzles n) (l : List (Fin k)) (U : Normal N) :=
  l.foldr (fun i B => (R.win i).plant (X i) B) U

theorem pack_cons (R : Ring n N r) (X : Puzzles n) (i : Fin k) (l : List (Fin k)) (U : Normal N) :
    R.pack X (i::l) U=(R.win i).plant (X i) (R.pack X l U) := rfl

structure Painted (R : Ring n N r) (X : Puzzles n) (l : List (Fin k)) (A : Normal N) : Prop where
  full : Filled N A
  blank : A.2=corner N
  short : ∀ j, Geo.weight (rowGoal N) A j≤2
  done : ∀ i, i∈l → (R.win i).Copy (X i) A
  free : ∀ i, i∉l → (R.win i).Fresh A
  clear : ∀ i, (R.win i).Guard A

theorem miss {p : Pos} (ne : i≠j) (h : Core (n i) (R.o i) p) :
    ¬Core (n j) (R.o j) p := fun z => ne (R.extent h.1 z.1)

theorem keep (R : Ring n N r) (X : Puzzles n) (A : Normal N)
    (ne : i≠j) (u : Number (n i)) :
    ((R.win j).plant (X j) A).1 ((R.win i).label u)=A.1 ((R.win i).label u) :=
  Window.new_plant (miss (R:=R) ne ((R.win i).core _))

theorem guard_after (ok : Legal X) (old : ∀ i, (R.win i).Guard A)
    (j i : Fin k) : (R.win i).Guard ((R.win j).plant (X j) A) := by
  intro z out p eq h
  by_cases m : Core (n j) (R.o j) (cell N z)
  · have ne : j≠i := by intro same; subst j; exact out m
    obtain ⟨u,rfl⟩ : ∃ u, (R.win j).label u=z := ⟨_,(R.win j).tag m⟩
    rw [(R.win j).old_plant _ _ u] at eq
    have f := Window.in_rect (W:=R.win j) (put_old _ ((ok.full j).1.labeled u)) m.1 eq
    exact ne (R.extent (i:=j) (j:=i) f h.1)
  rw [Window.new_plant (W:=R.win j) m] at eq
  exact old i z out p eq h

theorem Painted.cons (p : R.Painted X l A) (ok : Legal X) (off : i∉l) :
    R.Painted X (i::l) ((R.win i).plant (X i) A) := by
  refine ⟨Window.plant_full p.full (p.free i off) (ok.full _) (ok.blank _),p.blank,
    Window.plant_short _ p.short (ok.short _),?_,?_,guard_after ok p.clear i⟩
  · intro j m
    rcases List.mem_cons.mp m with rfl|mem
    · exact Window.old_plant _ _ _
    have ne : j≠i := fun h => off (h ▸ mem)
    intro z
    rw [R.keep _ _ ne]; exact p.done _ mem _
  intro j m z
  have ne : j≠i := fun h => m (List.mem_cons.mpr (Or.inl h))
  rw [R.keep _ _ ne]
  exact p.free j (fun h => m (List.mem_cons.mpr (Or.inr h))) z

theorem printed (h : R.Bare U) (ok : Legal X) (d : Distinct l) :
    R.Painted X l (R.pack X l U) ∧
    Geo.score N (R.pack X l U)=R.cells.length+1+total (l.map (fun i => Geo.score (n i) (X i))) := by
  induction l with
  | nil =>
    exact ⟨⟨h.full,h.blank,h.short,by intro i m; contradiction,fun i _ => h.origin i,h.clear⟩,
      h.length⟩
  | cons i l ih =>
    obtain ⟨q,r⟩ := ih d.2
    rw [pack_cons]
    refine ⟨q.cons ok d.1,?_⟩
    rw [Window.plant_score (q.free i d.1),r,List.map_cons,total]
    omega

theorem Painted.set (p : R.Painted X l A) (m : i∈l) : (R.win i).Set (X i) A :=
  ⟨p.done i m,p.clear i,by rw [p.blank]; exact R.avoid i _ (List.Mem.head _)⟩

#print axioms printed
#print axioms Painted.set
end Ring
end MDStair
