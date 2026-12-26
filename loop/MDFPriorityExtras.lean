-- SPDX-License-Identifier: MIT
-- 扩充实际导线表。先给每个新增端口一个不动点，再对左右两列分别重排。
import MDFPriorityVote
namespace MDBudget.Priority
open MDFlow MDScene DirectedTRVB Port
open MDFlow.Priority (Selector Tests New Pin mark embed extend undo pre post)
open MDBudget.Input (mapB map_ok collect collect_val collect_time append append_ok)
variable {V C : Type}

abbrev Extra (V C : Type) := List (Pin V C × Pin V C)

def fix (s : Selector C) (i b : Bool) : Pin V C × Pin V C :=
  (some (mark s i b),some (mark s i b))

def eight (c : C) : Extra V C :=
  [fix (c,false) false false,fix (c,false) false true,
   fix (c,false) true false,fix (c,false) true true,
   fix (c,true) false false,fix (c,true) false true,
   fix (c,true) true false,fix (c,true) true true]

theorem eight_mem (s : Selector C) (i b : Bool) :
    fix (V:=V) s i b∈eight s.1 := by
  obtain ⟨c,a⟩ := s
  cases a <;> cases i <;> cases b <;> simp [eight]

theorem eight_edge (w : Wire (Gate V C) C) (c : C) (p q : Pin V C) (h : (p,q)∈eight c) :
    extend w p=q := by
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> cases h <;> rfl

def pair (z : Base (Gate V C) C × Base (Gate V C) C) : Pin V C × Pin V C :=
  (embed z.1,embed z.2)

def expand (a : Source.Data (Gate V C) C) :=
  a.wire.map pair ++ gather eight a.clocks

variable {S : Schema V C} [DecidableEq V] [DecidableEq C]
variable {a : Source.Data (Gate V C) C}

theorem ext_hit (u : Source.Ready S.net [] a) (p : Pin V C) :
    (p,extend S.net.wire p)∈expand a := by
  have h (i : Base (Gate V C) C) :
      (embed i,extend S.net.wire (embed i))∈expand a := by
    rw [MDFlow.Priority.extend_old]
    exact mem_plus.mpr (.inl (List.mem_map.mpr ⟨(i,S.net.wire i),(u.e i _).mpr rfl,rfl⟩))
  rcases p with _|(⟨t,b⟩|⟨t⟩|⟨c|⟨s,i⟩,b⟩)
  · exact h none
  · exact h (some (.tap t b))
  · exact h (some (.back t))
  · exact h (some (.clock c b))
  · have m : s.1∈a.clocks := by rw [u.c];exact S.net.clocks.every _
    exact mem_plus.mpr (.inr (mem_gather.mpr ⟨s.1,m,eight_mem s i b⟩))

theorem ext_edge (u : Source.Ready S.net [] a) (p q : Pin V C) :
    (p,q)∈expand a ↔ extend S.net.wire p=q := by
  constructor
  · intro h
    rcases mem_plus.mp h with m|m
    · obtain ⟨⟨i,j⟩,hm,e⟩ := List.mem_map.mp m
      cases e
      exact (MDFlow.Priority.extend_old _ i).trans (congrArg embed ((u.e i j).mp hm))
    · obtain ⟨c,_,m⟩ := mem_gather.mp m
      exact eight_edge _ c p q m
  · intro h
    rw [←h]
    exact ext_hit u p

theorem ext_len (u : Source.Ready S.net [] a) :
    (expand a).length=Source.width S.net+8*S.tests.seq.length := by
  rw [expand,List.length_append,List.length_map,u.w,u.c,
    len_gather (f:=eight (V:=V)) (n:=8) _ (fun _ => rfl)]
  rfl

def expansion (d : Source.Data (Gate V C) C) : Bill (Extra V C) :=
  let x := mapB pair d.wire
  let y := collect (fun c => .one (eight c)) d.clocks
  let z := append x.val y.val
  ⟨z.val,x.time+y.time+z.time+1⟩

theorem expansion_ok (u : Source.Ready S.net [] a) :
    (expansion a).val=expand a ∧
    (expansion a).time≤3*Source.width S.net+11*S.tests.seq.length+4 := by
  have b := collect_time (fun c => .one (eight (V:=V) c)) a.clocks 9
    (fun _ _ => Nat.le_refl _)
  have m : a.clocks.length=S.tests.seq.length := congrArg List.length u.c
  rw [m] at b
  dsimp only [expansion]
  rw [(append_ok _ _).1,(append_ok _ _).2,(map_ok _ _).1,(map_ok _ _).2,collect_val,
    List.length_map,u.w]
  refine ⟨rfl,?_⟩
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) b) (Nat.le_refl _)) (Nat.le_refl 1)) ?_
  omega

#print axioms ext_edge
#print axioms expansion_ok
end MDBudget.Priority
