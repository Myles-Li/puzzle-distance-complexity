-- SPDX-License-Identifier: MIT
-- 仅正子句端口需要扫描文字表。辅助测试的顶点及极性由固定标签决定。
import MDFNames
namespace MDBudget.Input
open MDFlow MDFlow.Input
set_option synthInstance.maxSize 2000

abbrev Pin (cs : Raw) := Port (T cs) (C cs)
abbrev V (cs : Raw) := Pivot (Atom cs)
abbrev S (cs : Raw) := (triple cs).schema

def siteB (cs : Raw) : C cs → Place → Bill (Option (T cs))
  | .inl j,p =>
    let l := literalB cs j p
    ⟨some (.inl (some l.val)),l.time+1⟩
  | .inr (i,_),.a => .one (some (.inl (some (i,false))))
  | .inr (i,_),.b => .one (some (.inl (some (i,true))))
  | .inr (i,false),.c => .one (some (.inl (some (i,true))))
  | .inr (_,true),.c => .one (some (.inl none))

theorem site_ok (cs : Raw) (c : C cs) (p : Place) :
    (siteB cs c p).val=some (.inl ((S cs).atSite c p)) ∧
    (siteB cs c p).time≤literalCost cs+1 := by
  cases c with
  | inr q =>
    obtain ⟨i,b⟩ := q
    have u : 1≤literalCost cs+1 := by omega
    cases b <;> cases p <;> exact ⟨rfl,u⟩
  | inl j =>
    change some (Sum.inl (some (literalB cs j p).val))=
        some (Sum.inl (some (literal cs j p))) ∧
      (literalB cs j p).time+1≤literalCost cs+1
    rw [(literal_ok cs j p).1]
    exact ⟨rfl,Nat.succ_le_succ (literal_ok cs j p).2⟩

def hostB (cs : Raw) : Pin cs → Bill (Option (T cs))
  | .back t => .one (some t)
  | .tap (.inl _) _ => .one none
  | .tap (.inr (c,false)) i => siteB cs c (if i then .b else .a)
  | .tap (.inr (c,true)) false => .one (some (.inr (c,false)))
  | .tap (.inr (c,true)) true => siteB cs c .c
  | .clock c b => .one (if Triple.polarity c=b then some (.inr (c,true)) else none)

theorem host_ok (cs : Raw) (p : Pin cs) :
    (hostB cs p).val=(S cs).home (some p) ∧
    (hostB cs p).time≤literalCost cs+1 := by
  have u : 1≤literalCost cs+1 := by omega
  cases p with
  | back t => exact ⟨rfl,u⟩
  | clock c b => exact ⟨rfl,u⟩
  | tap t b =>
    cases t with
    | inl _ => exact ⟨rfl,u⟩
    | inr q =>
      obtain ⟨c,z⟩ := q
      cases z with
      | false => exact site_ok cs c (if b then .b else .a)
      | true =>
        cases b with
        | false => exact ⟨rfl,u⟩
        | true => exact site_ok cs c .c

def belongs (cs : Raw) (t : T cs) (p : Pin cs) : Bill Bool :=
  let u := hostB cs p
  ⟨decide (u.val=some t),u.time+1⟩

theorem belongs_ok (cs : Raw) (t : T cs) (p : Pin cs) :
    (belongs cs t p).val=decide ((S cs).home (some p)=some t) ∧
    (belongs cs t p).time≤literalCost cs+2 := by
  dsimp only [belongs]
  rw [(host_ok cs p).1]
  exact ⟨rfl,Nat.succ_le_succ (host_ok cs p).2⟩

#print axioms belongs_ok
end MDBudget.Input
