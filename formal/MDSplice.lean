-- SPDX-License-Identifier: MIT
-- 从逐格轨迹剥离一次完整进入。空格在核心里时，下一步仍只能取这个单元的牌。
import MDTag
import MDVReplay
namespace MDJoin
open MDVisit MDScene
set_option maxHeartbeats 950000
variable {I : Type} {i j : I} {p : Piece} {a b c x y : Cell} {w : Word} {l r e : Log I}

def paint (i : I) (w : Word) : Log I := w.map (Prod.mk i)

theorem edges_paint (i : I) (w : Word) : edges (paint i w)=w := by
  induction w with
  | nil => rfl
  | cons h w ih => exact congrArg (List.cons h) ih

theorem pick_paint [DecidableEq I] (i j : I) (w : Word) :
    select i (paint j w)=if j=i then w else [] := by
  induction w with
  | nil => simp [select,paint]
  | cons t w ih =>
    change select i ((j,t)::paint j w)=_
    obtain ⟨x,y⟩ := t
    rw [select,ih]; split <;> simp

theorem travel (v : Visit p x w y) : Trail x w y := by
  induction v with
  | stop => exact .cons .nil
  | next _ _ ih => exact .cons ih

theorem destination (v : Visit p x w y) : y∈p.outs ∧ y∉p.core := by
  induction v with
  | stop a b => exact ⟨a,b⟩
  | next _ _ ih => exact ih

namespace Dock
variable {D : Dock I}
def exterior (D : Dock I) (x : Cell) := ∀ i, x∉(D.part i).core

theorem outside {D : Dock I} {i : I} (h : x∈(D.part i).outs) : D.exterior x := by
  intro j hj
  have eq := D.src i j x (mem_cat.mpr (.inr h)) (mem_cat.mpr (.inl hj))
  subst j
  exact (D.well i).outCore x h hj

inductive Splice (D : Dock I) : Cell → Log I → Cell → Log I → Prop
  | stop {a} : Splice D a [] a []
  | part {a b c i v cs e}
      (enter : a∈(D.part i).ins) (here : Visit (D.part i) a v b)
      (more : Splice D b cs c e) :
      Splice D a ((i,a,b)::cs) c (paint i v ++ e)

theorem Splice.trail (run : D.Splice a l b e) :
    Trail a (edges l) b ∧ Trail a (edges e) b := by
  induction run with
  | stop => exact ⟨.nil,.nil⟩
  | part _ v _ ih =>
    refine ⟨.cons ih.1,?_⟩
    rw [edges,List.map_append]
    exact (show Trail _ (edges (paint _ _)) _ from by rw [edges_paint]; exact travel v).cat ih.2

theorem first_visit (log : D.proper e) (path : Trail a (edges e) b)
    (finish : D.exterior b) (here : a∈(D.part i).core++(D.part i).ins)
    (ne : e≠[]) :
    ∃ y w r, Visit (D.part i) a w y ∧ e=paint i w++r ∧ r.length<e.length ∧
      D.proper r ∧ Trail y (edges r) b := by
  induction e generalizing a with
  | nil => contradiction
  | cons k e ih =>
    obtain ⟨j,u,v⟩ := k
    change Trail a ((u,v)::edges e) b at path
    cases path with
    | cons tail =>
      obtain ⟨side,hit⟩ := log j a v (by simp)
      have eq := D.dst i j a here (mem_cat.mpr side.symm)
      subst j
      have valid : D.proper e := fun _ _ _ m => log _ _ _ (List.mem_cons_of_mem _ m)
      rcases hit with out|inner
      · exact ⟨v,[(a,v)],e,.stop out ((D.well i).outCore v out),rfl,
          Nat.lt_succ_self _,valid,tail⟩
      have notnil : e≠[] := by
        intro k
        subst e
        change Trail v [] b at tail
        cases tail
        exact finish _ inner
      obtain ⟨y,w,r,visit,eq,len,ok,last⟩ :=
        ih valid tail (mem_cat.mpr (.inl inner)) notnil
      refine ⟨y,(a,v)::w,r,.next inner visit,?_,Nat.lt.step len,ok,last⟩
      exact congrArg (List.cons (i,a,v)) eq

theorem cut_at_outputs (log : D.proper e) (path : Trail a (edges e) b)
    (start : D.exterior a) (finish : D.exterior b) :
    ∃ l, D.Splice a l b e := by
  have aux : ∀ n (e : Log I) (a : Cell), e.length≤n → D.proper e → Trail a (edges e) b →
      D.exterior a → ∃ l, D.Splice a l b e := by
    intro n
    induction n with
    | zero =>
      intro e a h ok p _
      cases e with
      | nil => cases p; exact ⟨[],.stop⟩
      | cons => simp at h
    | succ n ih =>
      intro e a size log path start
      cases e with
      | nil =>
        change Trail a [] b at path
        cases path
        exact ⟨[],.stop⟩
      | cons k e =>
        obtain ⟨i,u,v⟩ := k
        have eq : a=u := by cases path; rfl
        subst u
        have enter := (log i a v (by simp)).1.resolve_right (start _)
        obtain ⟨y,w,r,visit,eq,len,ok,last⟩ :=
          first_visit log path finish (mem_cat.mpr (.inr enter)) (by simp)
        obtain ⟨cs,more⟩ := ih r y (by omega) ok last (outside (destination visit).1)
        rw [eq]
        exact ⟨_,.part enter visit more⟩
  exact aux e.length e a (Nat.le_refl _) log path start

theorem Splice.summary [DecidableEq I] (run : D.Splice a l b e) (i : I) :
    ∃ parts, Visits (D.part i) (select i l) parts ∧ select i e=join parts := by
  induction run with
  | stop => exact ⟨[],.nil,rfl⟩
  | @part a b _c j v cs e enter here _more ih =>
    obtain ⟨r,base,eq⟩ := ih
    rw [select,select_app,pick_paint,eq]
    by_cases h : j=i
    · subst j
      rw [if_pos rfl,if_pos rfl]
      exact ⟨v::r,.cons enter here base,rfl⟩
    rw [if_neg h,if_neg h]
    exact ⟨r,base,rfl⟩

theorem Splice.ports (run : D.Splice a l b e) :
    ∀ i x y, (i,x,y)∈l → x∈(D.part i).ins ∧ y∈(D.part i).outs := by
  induction run with
  | stop => simp
  | part enter here _more ih =>
    intro i x y m
    rcases List.mem_cons.mp m with h|k
    · cases h; exact ⟨enter,(destination here).1⟩
    exact ih i x y k

theorem read [DecidableEq I] {t : Stock}
    (path : Trail a w b) (sol : Play false D.base w t) (last : Settled t)
    (start : D.exterior a) (finish : D.exterior b) :
    ∃ l, Trail a (edges l) b ∧
      (∀ i x y, (i,x,y)∈l → x∈(D.part i).ins ∧ y∈(D.part i).outs) ∧
      ∀ i, Legal (D.part i) (select i l) := by
  obtain ⟨e,g,good,localOK⟩ := tag sol D.start (bank:=D.init) rfl
    (fun i => straight.base (D.part i)) last
  subst w
  obtain ⟨l,sp⟩ := cut_at_outputs good path start finish
  refine ⟨l,sp.trail.1,sp.ports,?_⟩
  intro i
  obtain ⟨parts,v,eq⟩ := sp.summary i
  refine ⟨parts,v,v.shape,?_⟩
  rw [←eq]
  exact localOK i
end Dock
end MDJoin
#print axioms MDJoin.Dock.read

