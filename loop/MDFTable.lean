-- SPDX-License-Identifier: MIT
-- 每段主线或子程序按原始端口表首尾相接，导线查询在有限表上实施。
import MDFChrono
namespace MDFlow
open MDScene DirectedTRVB Port

variable {A B T C : Type} {x y : A} {xs : List A}

theorem apart_image (d : Apart xs) {f : A → B} (inj : ∀ a b, f a=f b → a=b) :
    Apart (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    refine ⟨?_,ih d.2⟩
    intro m
    obtain ⟨j,h,e⟩ := List.mem_map.mp m
    exact d.1 ((inj _ _ e) ▸ h)

theorem apart_keep (d : Apart xs) (p : A → Bool) : Apart (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    rw [List.filter]
    split
    · exact ⟨fun m => d.1 (List.mem_filter.mp m).1,ih d.2⟩
    · exact ih d.2

def links (p : A) : List A → A → List (A × A)
  | [],z => [(p,z)]
  | i::xs,z => (p,i)::links i xs z

theorem links_src (p : A) (xs : List A) (z : A) :
    (links p xs z).map Prod.fst=p::xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih => simp [links,ih]

theorem links_dst (p : A) (xs : List A) (z : A) :
    (links p xs z).map Prod.snd=xs++[z] := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih => simp [links,ih]

def lookupKey [DecidableEq A] (key put : B → A) (p : A) : List B → A
  | [] => p
  | i::xs => if key i=p then put i else lookupKey key put p xs

theorem lookupKey_hit [DecidableEq A] {key put : B → A} {a : B} {table : List B}
    (d : Apart (table.map key)) (m : a∈table) :
    lookupKey key put (key a) table=put a := by
  induction table with
  | nil => contradiction
  | cons i ys ih =>
    rw [lookupKey]
    rcases List.mem_cons.mp m with e|m
    · subst i; rw [if_pos rfl]
    have ne : key i≠key a := fun e => d.1 (List.mem_map.mpr ⟨a,m,e.symm⟩)
    rw [if_neg ne]
    exact ih d.2 m

-- 程序由一条主线和每个 Tap 自己的一条子程序组成。
def marker : Option T → Base T C
  | none => none
  | some t => some (back t)

structure Program (T C : Type) where
  code : Option T → List (Port T C)
  home : Base T C → Option T

def Program.block (D : Program T C) (k : Option T) : List (Base T C) :=
  marker k :: (D.code k).map some

structure Partition (D : Program T C) : Prop where
  clean : ∀ k, Apart (D.block k)
  owner : ∀ p k, p∈D.block k ↔ D.home p=k

def Program.table (D : Program T C) (k : Option T) : List (Base T C × Base T C) :=
  links (marker k) ((D.code k).map some) (marker k)

def Program.keys (D : Program T C) (k : Option T) :=
  (D.table k).map Prod.fst

def Program.values (D : Program T C) (k : Option T) :=
  (D.table k).map Prod.snd

theorem Program.source (D : Program T C) (k : Option T) : D.keys k=D.block k := links_src _ _ _

theorem Program.target (D : Program T C) (k : Option T) :
    D.values k=(D.code k).map some++[marker k] := links_dst _ _ _

namespace Partition
variable {D : Program T C} {k : Option T} {p q : Base T C}

theorem src (d : Partition D) (k : Option T) : Apart (D.keys k) := by
  rw [D.source]; exact d.clean k

theorem dst (d : Partition D) (k : Option T) : Apart (D.values k) := by
  rw [D.target]
  have a := d.clean k
  refine apart_join a.2 ⟨by simp,True.intro⟩ ?_
  intro i h m
  have eq := (List.mem_cons.mp m).resolve_right (fun z => nomatch z)
  subst i; exact a.1 h

theorem keys (d : Partition D) : p∈D.keys k ↔ D.home p=k := by
  rw [D.source,d.owner]

theorem values (d : Partition D) : p∈D.values k ↔ D.home p=k := by
  rw [D.target,←d.owner,Program.block,mem_plus]
  simp only [List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm]

end Partition

variable [DecidableEq T] [DecidableEq C]
def Program.wire (D : Program T C) : Wire T C :=
  fun p => lookupKey Prod.fst Prod.snd p (D.table (D.home p))

def Program.rev (D : Program T C) : Wire T C :=
  fun p => lookupKey Prod.snd Prod.fst p (D.table (D.home p))

namespace Partition
variable {D : Program T C} {k : Option T} {p q : Base T C}

theorem edge (d : Partition D) (m : (p,q) ∈ D.table k) :
    D.wire p=q ∧ D.rev q=p := by
  have hp : D.home p=k := d.keys.mp (List.mem_map.mpr ⟨_,m,rfl⟩)
  have hq : D.home q=k := d.values.mp (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [Program.wire,Program.rev,hp,hq]
  exact ⟨lookupKey_hit (d.src k) m,lookupKey_hit (d.dst k) m⟩

theorem left (d : Partition D) (p : Base T C) : D.rev (D.wire p)=p := by
  obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp ((d.keys (p:=p)).mpr rfl)
  change i=p at e
  subst i
  rw [(d.edge m).1,(d.edge m).2]

theorem right (d : Partition D) (p : Base T C) : D.wire (D.rev p)=p := by
  obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp ((d.values (p:=p)).mpr rfl)
  change j=p at e
  subst j
  rw [(d.edge m).2,(d.edge m).1]

end Partition

def Program.install (D : Program T C) (d : Partition D) (t : Enum T) (c : Enum C)
    (guard : T) : Net T C := ⟨t,c,D.wire,D.rev,d.left,d.right,guard⟩

#print axioms Partition.left
#print axioms Partition.right
end MDFlow
