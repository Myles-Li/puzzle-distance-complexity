-- SPDX-License-Identifier: MIT
-- 按照端口次序从各门取出访问片段。每次只消耗对应单元表的第一项。
import MDSplice
namespace MDJoin
open MDVisit MDScene
set_option maxHeartbeats 1200000
variable {I : Type} {i j : I} {p : Piece} {a b c x y : Cell} {w : Word}
  {l r e : Log I} {D : Dock I}

theorem relax {s t : Stock} (h : Play false s w t) : Play true s w t := by
  induction h with
  | nil => exact .nil
  | cons act _ ih =>
    obtain ⟨cost,hole,z,hit,_⟩ := act
    exact .cons ⟨cost,hole,z,hit,.inl rfl⟩ ih

namespace Dock
variable [DecidableEq I]

theorem weave (tr : Trail a (edges l) b) {plans : I → List Word}
    (ready : ∀ i, Visits (D.part i) (select i l) (plans i)) :
    ∃ e, D.Splice a l b e ∧ ∀ i, select i e=join (plans i) := by
  induction l generalizing a plans with
  | nil =>
    cases tr
    refine ⟨[],.stop,?_⟩
    intro i
    have v := ready i
    rw [select] at v
    generalize plans i=u at *
    cases v
    rfl
  | cons k l ih =>
    obtain ⟨i,x,y⟩ := k
    change Trail a ((x,y)::edges l) b at tr
    cases tr with
    | cons tail =>
      have v := ready i
      rw [select,if_pos rfl] at v
      generalize defp : plans i=words at v
      cases v with
      | @cons _ _ pass _ rest enter route visits =>
        let next := fun j => if i=j then rest else plans j
        have active (j) : Visits (D.part j) (select j l) (next j) := by
          by_cases h : i=j
          · subst j; simpa [next] using visits
          have old := ready j
          rw [select,if_neg h] at old
          simpa [next,h] using old
        obtain ⟨r,s,eq⟩ := ih tail active
        refine ⟨_,.part enter route s,?_⟩
        intro j
        rw [select_app,pick_paint,eq]
        by_cases h : i=j
        · subst j; simp only [next,defp,if_true,join]
        simp [next,h]

theorem pass_scope (v : Visit p a w b) (first : a∈p.ins ∨ a∈p.core)
    {x y : Cell} (hit : (x,y)∈w) : ends p x y := by
  induction v with
  | stop out _ => simp at hit; obtain ⟨rfl,rfl⟩ := hit; exact ⟨first,.inl out⟩
  | next inner _ ih =>
    rcases List.mem_cons.mp hit with e|m
    · cases e; exact ⟨first,.inr inner⟩
    exact ih (.inr inner) m

theorem Splice.scope (s : D.Splice a l b e) :
    ∀ x y, (x,y)∈edges e → ∃ i, ends (D.part i) x y := by
  induction s with
  | stop => simp [edges]
  | @part _ _ _ i v _ _ enter vis _ ih =>
    intro x y h
    rw [edges,List.map_append] at h
    rcases mem_cat.mp h with m|m
    · change (x,y)∈edges (paint i v) at m
      rw [edges_paint] at m
      exact ⟨i,pass_scope vis (.inl enter) m⟩
    exact ih x y m


def sums (f : I → Nat) : List I → Nat
  | [] => 0
  | i::l => f i + sums f l

theorem sums_bump (ids : List I) (ok : Fresh ids) (i : I) (k : Nat)
    (f g : I → Nat) (bound : ∀ j, g j=f j+(if i=j then k else 0)) :
    sums g ids = sums f ids+(if i∈ids then k else 0) := by
  induction ids with
  | nil => simp [sums]
  | cons j ids ih =>
    rw [sums,sums,bound j,ih ok.2]
    by_cases eq : i=j
    · subst j; simp [ok.1]; omega
    simp [eq]; omega

theorem counts (D : Dock I) (e : Log I) :
    sums (fun i => (select i e).length) D.ids=e.length := by
  induction e with
  | nil =>
    suffices ∀ ids : List I, sums (fun i => (select i []).length) ids=0 from this _
    intro ids; induction ids <;> simp_all [sums,select]
  | cons u e ih =>
    obtain ⟨i,x,y⟩ := u
    rw [sums_bump D.ids D.clean i 1 (fun j => (select j e).length),ih,if_pos (D.all i)]
    · rfl
    intro j
    by_cases eq : i=j <;> simp [select,eq]

theorem price_cat (s t : Stock) : amount (s++t)=amount s+amount t := by
  induction s with
  | nil => simp [amount]
  | cons u s ih =>
    obtain ⟨x,y⟩ := u
    change md x y+amount (s++t)=(md x y+amount s)+amount t
    rw [ih,Nat.add_assoc]

theorem price_pack (f : I → Stock) (ids : List I) :
    sums (fun i => amount (f i)) ids=amount (pack f ids) := by
  induction ids with
  | nil => rfl
  | cons j ids ih => simp only [sums,pack,price_cat,ih]


-- 允许指定的一个门多付两步，局部拼接后全盘也仅多付这两步。
theorem write (D : Dock I) (tr : Trail a (edges l) b) (free : a∉D.base.map Prod.fst)
    (paid : Bool) (u : I)
    (work : ∀ i, if paid=true ∧ i=u then Extra (D.part i) (select i l)
                   else Legal (D.part i) (select i l)) :
    ∃ w t, Trail a w b ∧ Play true D.base w t ∧ Settled t ∧
           w.length=amount D.base+(if paid then 2 else 0) ∧
           ∀ x y, (x,y)∈w → ∃ i, ends (D.part i) x y := by
  have prep : ∀ i, ∃ parts, Visits (D.part i) (select i l) parts ∧
      (∃ t, Play true (D.init i) (join parts) t ∧ Settled t) ∧
      (join parts).length=amount (D.init i)+(if u=i then (if paid then 2 else 0) else 0) := by
    intro i
    have localOK := work i
    by_cases pay : paid=true ∧ i=u
    · rw [if_pos pay] at localOK
      obtain ⟨parts,v,⟨_,ok⟩,len⟩ := localOK
      exact ⟨parts,v,ok,by rw [if_pos pay.2.symm,if_pos pay.1]; exact len⟩
    rw [if_neg pay] at localOK
    obtain ⟨parts,v,⟨_,t,play,done⟩,len⟩ := (D.well i).length localOK
    refine ⟨parts,v,⟨t,relax play,done⟩,?_⟩
    by_cases eq : u=i
    · have no : paid≠true := fun h => pay ⟨h,eq.symm⟩
      rw [if_pos eq,if_neg no]; exact len
    rw [if_neg eq]; exact len
  obtain ⟨plans,go⟩ := Classical.axiomOfChoice prep
  obtain ⟨e,sp,per⟩ := weave tr (fun i => (go i).1)
  have solved : each D.init true e := by
    intro i; rw [per]; exact (go i).2.1
  obtain ⟨t,run,done⟩ := D.fuse solved sp.trail.2 D.start
    (fun z m => free (List.mem_map.mpr ⟨_,m,rfl⟩))
  refine ⟨edges e,t,sp.trail.2,run,done,?_,sp.scope⟩
  rw [edges,List.length_map,←counts D e,
    sums_bump D.ids D.clean u (if paid then 2 else 0) (fun i => amount (D.init i)),
    price_pack,if_pos (D.all u)]
  · rfl
  intro j
  rw [per]; exact (go j).2.2

end Dock
end MDJoin
#print axioms MDJoin.Dock.write

