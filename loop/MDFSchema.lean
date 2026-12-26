-- SPDX-License-Identifier: MIT
-- 单色三元子句。在一次测试中，三个位置均要求相同的布尔时段。
import MDFEnums
namespace MDFlow
open DirectedTRVB Port MDScene

inductive Place | a | b | c deriving DecidableEq, Repr

structure Schema (V C : Type) where
  vars : Enum V
  tests : Enum C
  guard : V
  atSite : C → Place → V
  neg : C → Bool

abbrev Gate (V C : Type) := Sum V (C × Bool)
abbrev Event (V C : Type) := Port (Gate V C) C

namespace Schema
variable {V C : Type} (S : Schema V C)

def taps : Enum (Gate V C) := union S.vars (double S.tests)
theorem taps_size : S.taps.seq.length=S.vars.seq.length+2*S.tests.seq.length := by
  rw [taps,union_size,double_size]

-- 主线的三段是早通道、各测试的固定通道、晚通道。
def staff (b : Bool) : List (Event V C) := S.vars.seq.map (fun v => tap (.inl v) b)
def mid : List (Event V C) := S.tests.seq.map (fun c => clock c (!(S.neg c)))
def root : List (Event V C) := (S.staff false ++ S.mid) ++ S.staff true

def extra (c : C) : List (Event V C) :=
  [tap (.inr (c,false)) false,tap (.inr (c,false)) true,
   tap (.inr (c,true)) false,tap (.inr (c,true)) true, clock c (S.neg c)]

def pool : List (Event V C) := gather S.extra S.tests.seq

theorem mem_staff {b : Bool} {p : Event V C} :
    p∈S.staff b ↔ ∃ v : V, tap (.inl v) b=p := by
  simp [staff,List.mem_map,S.vars.every]
theorem mem_mid {p : Event V C} :
    p∈S.mid ↔ ∃ c, clock c (!(S.neg c))=p := by
  simp [mid,List.mem_map,S.tests.every]
theorem mem_pool {p : Event V C} :
    p∈S.pool ↔ ∃ c, p∈S.extra c := by
  simp [pool,mem_gather,S.tests.every]

theorem root_clean : Apart S.root := by
  unfold root
  have f : ∀ b, Apart (S.staff b) := by
    intro b
    apply apart_image S.vars.clean
    intro i j h
    injection h with h
    exact Sum.inl.inj h
  have g : Apart S.mid := by
    apply apart_image S.tests.clean
    intro i j h
    injection h
  refine apart_join (apart_join (f false) g ?_) (f true) ?_
  · intro p h m
    obtain ⟨v,rfl⟩ := (S.mem_staff).mp h
    obtain ⟨c,e⟩ := S.mem_mid.mp m
    contradiction
  · intro p h m
    obtain ⟨v,rfl⟩ := S.mem_staff.mp m
    rcases mem_plus.mp h with h|h
    · obtain ⟨u,e⟩ := S.mem_staff.mp h
      cases e
    · obtain ⟨c,e⟩ := S.mem_mid.mp h
      contradiction

def source : Event V C → Option C
  | .tap (.inr (c,_)) _ | .clock c _ => some c
  | _ => none

theorem pool_clean : Apart S.pool := by
  refine apart_gather S.tests.clean source (by intro c; simp [extra,Apart]) ?_
  intro c p h
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e <;> subst p <;> rfl

def home : Base (Gate V C) C → Option (Gate V C)
  | none => none
  | some (.back t) => some t
  | some (.tap (.inl _) _) => none
  | some (.tap (.inr (c,false)) i) => some (.inl (S.atSite c (if i then .b else .a)))
  | some (.tap (.inr (c,true)) false) => some (.inr (c,false))
  | some (.tap (.inr (c,true)) true) => some (.inl (S.atSite c .c))
  | some (.clock c b) => if S.neg c=b then some (.inr (c,true)) else none

-- 每个子程序按子句枚举顺序，收集以自己为宿主的入口。
variable [DecidableEq V] [DecidableEq C]
def program : Program (Gate V C) C where
  home := S.home
  code
    | none => S.root
    | some t => S.pool.filter (fun p => decide (S.home (some p)=some t))

#print axioms pool_clean
end Schema
end MDFlow
