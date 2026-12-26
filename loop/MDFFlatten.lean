-- SPDX-License-Identifier: MIT
-- 按主程序与各调用门的顺序合并边表。正反向键都完整且不重。
import MDFCount
namespace MDBudget.Input
open MDFlow MDScene DirectedTRVB
variable {A B E T C : Type}

theorem gather_map (f : A → List B) (g : B → E) (ks : List A) :
    (gather f ks).map g=gather (fun k => (f k).map g) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [gather,List.map_append,ih,gather]

def flatten (D : Program T C) (e : Enum T) :=
  gather D.table (optional e).seq

theorem flat_index (D : Program T C) (e : Enum T)
    (key : Base T C × Base T C → Base T C)
    (clean : ∀ k,Apart ((D.table k).map key))
    (owner : ∀ p k,p∈(D.table k).map key ↔ D.home p=k) :
    Apart ((flatten D e).map key) ∧ (∀ p,p∈(flatten D e).map key) := by
  rw [flatten,gather_map]
  constructor
  · refine apart_gather (optional e).clean (fun p => some (D.home p)) clean ?_
    exact fun k p m => congrArg some ((owner p k).mp m)
  · intro p
    exact mem_gather.mpr ⟨D.home p,(optional e).every _,(owner p _).mpr rfl⟩

variable {D : Program T C}

theorem flat_keys (d : Partition D) (e : Enum T) :
    Apart ((flatten D e).map Prod.fst) ∧ (∀ p,p∈(flatten D e).map Prod.fst) :=
  flat_index D e Prod.fst d.src (fun _ _ => d.keys)

theorem flat_rev (d : Partition D) (e : Enum T) :
    Apart ((flatten D e).map Prod.snd) ∧ (∀ p,p∈(flatten D e).map Prod.snd) :=
  flat_index D e Prod.snd d.dst (fun _ _ => d.values)

theorem flat_size (d : Partition D) (e : Enum T) (f : Enum C) :
    (flatten D e).length=3*e.seq.length+2*f.seq.length+1 := by
  obtain ⟨a,b⟩ := flat_keys d e
  have z := enum_length a b (optional (portEnum e f))
  rw [List.length_map,optional_size,port_size] at z
  exact z

variable [DecidableEq T] [DecidableEq C]

theorem flat_edge (d : Partition D) (e : Enum T) (p q : Base T C) :
    (p,q)∈flatten D e ↔ D.wire p=q := by
  constructor
  · intro m
    obtain ⟨_,_,a⟩ := mem_gather.mp m
    exact (d.edge a).1
  · intro h
    obtain ⟨⟨i,j⟩,m,z⟩ := List.mem_map.mp ((flat_keys d e).2 p)
    change i=p at z
    subst i
    obtain ⟨_,_,u⟩ := mem_gather.mp m
    rw [←h,(d.edge u).1]
    exact m

theorem flat_lookup (d : Partition D) (e : Enum T) (p : Base T C) :
    lookupKey Prod.fst Prod.snd p (flatten D e)=D.wire p :=
  lookupKey_hit (flat_keys d e).1 ((flat_edge d e p _).mpr rfl)

#print axioms flat_lookup
#print axioms flat_size
end MDBudget.Input
