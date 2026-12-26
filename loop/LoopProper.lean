-- 通用字论。若更短表示既不可能保留首步又不可能保留尾步，则每个真连续子词都最短。
import LoopBoundWord
namespace LoopLock.Sharp
open Step

def Equivalent (n : Int) (u v : Word) : Prop :=
  ∀ p, inside n p → canon n (run n p u) = canon n (run n p v)

def Geodesic (n : Int) (u : Word) : Prop :=
  Legal n u ∧ ∀ v, Legal n v → Equivalent n u v → u.length≤v.length

def ProperGeodesic (n : Int) (w : Word) : Prop :=
  ∀ a u b : Word, w=a++u++b → u.length<w.length → Geodesic n u

theorem Equivalent.at_all {n : Int} {u v : Word} (e : Equivalent n u v) (hn : 0<n) (p : Cell) :
    canon n (run n p u)=canon n (run n p v) := by
  have h := e _ (canon_inside hn p)
  rw [run_canon,run_canon] at h
  exact h

theorem Equivalent.inverse {n : Int} {u v : Word} (e : Equivalent n u v) (hn : 0<n) :
    Equivalent n (undo u) (undo v) := by
  intro p _
  have h := e.at_all hn (run n p (undo u))
  have eq : ∀ w : Word, run n (run n p (undo w)) w=p := by
    intro w
    have a := undo_run n p (undo w)
    rw [undo_undo] at a; exact a
  apply canon_same.mpr
  apply run_rev (w:=v)
  apply canon_same.mp
  rw [←h,eq,eq]

theorem Equivalent.replace {n : Int} {u v a b : Word} {P : Board}
    (e : Equivalent n u v) (hn : 0<n) (done : Reaches n P (a++u++b)) :
    Reaches n P (a++v++b) := by
  intro p hp
  rw [←done _ hp,run_append,run_append,run_append,run_append]
  exact canon_same.mpr (run_same (canon_same.mp (e.at_all hn _).symm) b)

theorem Geodesic.inverse {n : Int} {u : Word} (h : Geodesic n u) (hn : 0<n) :
    Geodesic n (undo u) := by
  refine ⟨h.1.undo_legal,?_⟩
  intro v legal eq
  have a := eq.inverse hn
  rw [undo_undo] at a
  have e := h.2 _ legal.undo_legal a
  rw [undo_len] at e
  rw [undo_len]
  exact e

theorem ProperGeodesic.inverse {n : Int} {w : Word} (h : ProperGeodesic n w) (hn : 0<n) :
    ProperGeodesic n (undo w) := by
  intro a u b eq lt
  have e := congrArg undo eq
  rw [undo_undo,undo_append,undo_append,←List.append_assoc] at e
  rw [undo_len] at lt
  have t := h _ _ _ e (by rw [undo_len]; exact lt)
  have r := t.inverse hn
  rw [undo_undo] at r
  exact r

theorem exists_tail (xs : Word) (h : xs ≠ []) : ∃ ys i, xs=ys++[i] := by
  induction xs with
  | nil => contradiction
  | cons s xs ih =>
    by_cases e : xs=[]
    · subst xs; exact ⟨[],s,rfl⟩
    · obtain ⟨ys,i,t⟩ := ih e
      exact ⟨s::ys,i,by rw [t]; rfl⟩

theorem tail_eq {xs ys : Word} {a b : Step} (e : xs++[a]=ys++[b]) : a=b := by
  have t := congrArg List.reverse e
  rw [List.reverse_append,List.reverse_append] at t
  change a::xs.reverse = b::ys.reverse at t
  exact (List.cons.inj t).1

theorem boundaries {n : Int} {w : Word} {P : Board} {s t : Step}
    (hn : 0<n) (legal : Legal n w) (done : Reaches n P w)
    (start : ∃ u, w=s::u) (stop : ∃ u, w=u++[t])
    (first : ∀ v, Legal n v → Reaches n P v → ∀ rest, v=s::rest → w.length≤v.length)
    (last : ∀ v, Legal n v → Reaches n P v → ∀ rest, v=rest++[t] → w.length≤v.length) :
    ProperGeodesic n w := by
  intro a u b form lt
  have h := legal
  have m := done
  rw [form] at h m
  have g := legal_parts h
  have k := legal_parts g.1
  refine ⟨k.2,?_⟩
  intro v l e
  have valid := (k.1.append l).append g.2
  have solved := e.replace hn m
  suffices w.length ≤ (a++v++b).length by
    rw [form,List.length_append,List.length_append,List.length_append,List.length_append] at this
    omega
  cases a with
  | cons i a =>
    obtain ⟨r,h⟩ := start
    have e : i=s := (List.cons.inj (show i::(a++u++b) = s::r from form.symm.trans h)).1
    subst i
    exact first _ valid solved _ rfl
  | nil =>
    have ne : b≠[] := by
      intro eq; subst b
      rw [form,List.nil_append,List.append_nil] at lt
      omega
    obtain ⟨r,i,h⟩ := exists_tail b ne
    subst b
    obtain ⟨q,tq⟩ := stop
    rw [←List.append_assoc] at form
    have eq := tail_eq (form.symm.trans tq)
    subst i
    exact last _ valid solved _ (List.append_assoc _ _ _).symm

theorem bound_proper {n a z : Int} {mid vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (ord : Order vs (a::(mid++[z]))) (two : pieces es (a::(mid++[z]))=2)
    (am : (a,a) ∈ slots vs es cap) (zm : (z,z) ∈ slots vs es cap)
    (an : NonEnd vs es a) (zn : NonEnd vs es z) :
    ProperGeodesic n (undo (boundWord n vs es cap a mid z)) := by
  have ok := bound_spec g h ord
  have sz := ok.2.2
  rw [two] at sz
  obtain ⟨⟨d,u,hu⟩,⟨e,v,hv⟩⟩ := promoted_ends g h ord am zm
  apply ProperGeodesic.inverse _ (side_size h).1
  apply boundaries (side_size h).1 ok.1 ok.2.1 ⟨u,hu⟩ ⟨v,hv⟩
  · intro t lt st r f
    have b := forbidden_first g h m am an lt st f
    omega
  · intro t lt st r f
    have b := forbidden_last g h m zm zn lt st f
    omega

#print axioms boundaries
#print axioms bound_proper
end LoopLock.Sharp
