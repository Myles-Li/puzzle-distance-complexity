-- SPDX-License-Identifier: MIT
import MDVPrice

/-!
局部必要条件的穷尽核验。进入一次访问后，下一步只能从上一个空格终点出发，
直到出口才允许选取任一入口。检查器枚举入口和实际牌，不先假设调用顺序。
-/
namespace MDVisit
set_option maxHeartbeats 1000000

def read (p : Piece) : Option Cell → Word → Word
  | _,[] => []
  | input,(x,y)::w =>
    let entry := input.getD x
    if y∈p.core then read p (some entry) w else (entry,y)::read p none w

variable {p : Piece} {x y : Cell} {w calls : Word} {parts : List Word}

theorem Visit.read_append (v : Visit p x w y) (a : Option Cell) (tail : Word) :
    read p a (w++tail)=(a.getD x,y)::read p none tail := by
  induction v generalizing a with
  | stop _ off => simp [read,off]
  | next hit _ ih =>
    rw [List.cons_append,read,if_pos hit,ih]
    rfl

theorem Visits.read_join (v : Visits p calls parts) :
    read p none (join parts)=calls := by
  induction v with
  | nil => rfl
  | cons _ visit _ ih => rw [join,visit.read_append,ih]; rfl

def entries (p : Piece) : Option Cell → List Cell
  | none => p.ins
  | some y => [y]

def settledB (s : Stock) := s.all (fun t => decide (t.1=t.2))

theorem settled_iff (s : Stock) : settledB s=true ↔ Settled s := by
  simp only [settledB,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x y m => h (x,y) m,fun h t m => h t.1 t.2 m⟩

def survey (p : Piece) (allowed : List Word) :
    Nat → Stock → Option Cell → Word → Bool
  | 0,s,q,rev =>
    if q=none ∧ settledB s=true then decide (read p none rev.reverse∈allowed) else true
  | n+1,s,q,rev =>
    (entries p q).all fun x =>
      s.all fun t =>
        if md x t.1=1 ∧ md x t.2+1=md t.1 t.2 then
          survey p allowed n (move s x t.1) (after p t.1) ((x,t.1)::rev)
        else true

def exhaustive (p : Piece) (allowed : List Word) :=
  survey p allowed (amount p.tiles) p.tiles none []

variable {allowed : List Word} {s t : Stock} {q : Option Cell} {rev : Word}

theorem entries_mem (h : Begin p q x) : x∈entries p q := by
  cases q with
  | none => exact h
  | some y => exact List.mem_cons.mpr (Or.inl h)

theorem survey_ok (run : Play false s w t) (endOk : Settled t)
    (form : Shape p q w) (test : survey p allowed w.length s q rev=true) :
    read p none (rev.reverse++w) ∈ allowed := by
  induction run generalizing q rev with
  | nil =>
    cases form
    simp only [List.length_nil,survey,(settled_iff _).mpr endOk,if_true,
      and_self,decide_eq_true_eq] at test
    rw [List.append_nil]
    exact test
  | @cons s t x y w act _ ih =>
    cases form with
    | cons start _ tail =>
      obtain ⟨near,_,z,m,h⟩ := act
      have fall := h.resolve_left (by decide)
      rw [List.length_cons,survey] at test
      have cand := List.all_eq_true.mp (List.all_eq_true.mp test x (entries_mem start)) (y,z) m
      rw [if_pos (show md x y=1 ∧ md x z+1=md y z from ⟨near,fall⟩)] at cand
      have found := ih endOk tail cand
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using found

theorem exhaustive_ok (good : Well p) (ok : exhaustive p allowed=true)
    (v : Legal p calls) : calls∈allowed := by
  obtain ⟨parts,vs,⟨shape,t,run,final⟩,len⟩ := good.length v
  unfold exhaustive at ok
  rw [←len] at ok
  have h : read p none (join parts) ∈ allowed := survey_ok run final shape ok
  rwa [vs.read_join] at h

end MDVisit
