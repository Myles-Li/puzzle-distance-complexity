-- SPDX-License-Identifier: MIT
-- 原始公式到实表。排序和散列都不是前提，重复构造同一子表也逐次计费。
import MDFTraceBill
namespace MDBudget.Input
open MDFlow MDScene MDFlow.Input DirectedTRVB
set_option synthInstance.maxSize 2000

structure Bundle (cs : Raw) where
  taps : List (T cs)
  clocks : List (C cs)
  guard : T cs
  wire : Edges cs
  modes : List (T cs × Bool)
  trace : List (Pin cs)

-- modes 只对门标签作常数次模式匹配。根入口为保底变量 none 的调用门。
def build (cs : Raw) : Bill (Bundle cs) :=
  let t := tapsB cs
  let c := clocksB cs
  let w := wireB cs
  let v := mapB (fun x => (x,modes cs x)) t.val
  let z := traceB cs w.val
  ⟨⟨t.val,c.val,.inl none,w.val,v.val,z.val⟩,t.time+c.time+w.time+v.time+z.time+1⟩

def cap (m : Nat) := 2*enumCost m+wireCost m+40*m+20+traceCost m

theorem polynomial {cs : Raw} (h : Three cs) : (build cs).time≤cap cs.length := by
  obtain ⟨a,b⟩ := taps_ok h
  have c := (clocks_ok h).2
  obtain ⟨u,v⟩ := wire_ok h
  have z := (trace_ok h).2
  have r : (S cs).taps.seq.length≤20*cs.length+9 := (linear h).1
  dsimp only [build,cap]
  rw [(map_ok _ _).2,a,u]
  unfold enumCost at *

  omega

theorem tables {cs : Raw} (h : Three cs) :
    (build cs).val.taps=(net cs).taps.seq ∧
    (build cs).val.clocks=(net cs).clocks.seq ∧
    (build cs).val.guard=(net cs).guard ∧
    (build cs).val.wire=wires cs ∧
    (build cs).val.modes=(net cs).taps.seq.map (fun x => (x,modes cs x)) ∧
    (build cs).val.trace=trace cs := by
  dsimp only [build]
  rw [(map_ok _ _).1,(taps_ok h).1,(clocks_ok h).1,(wire_ok h).1,(trace_ok h).1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wire_table {cs : Raw} (h : Three cs) :
    Apart ((build cs).val.wire.map Prod.fst) ∧
    Apart ((build cs).val.wire.map Prod.snd) ∧
    (build cs).val.wire.length=width cs ∧
    (∀ p q,(p,q)∈(build cs).val.wire ↔ (net cs).wire p=q) ∧
    (∀ p q,(p,q)∈(build cs).val.wire ↔ (net cs).reverse q=p) := by
  rw [(tables h).2.2.2.1]
  have d := (S cs).partition
  refine ⟨(flat_keys d _).1,(flat_rev d _).1,wiresLen cs,flat_edge d _,?_⟩
  intro p q
  rw [wires,flat_edge d]
  change (net cs).wire p=q ↔ (net cs).reverse q=p
  constructor
  · intro e
    rw [←e,(net cs).left]
  · intro e
    rw [←e,(net cs).right]

theorem mode_table {cs : Raw} (h : Three cs) :
    (build cs).val.modes.map Prod.fst=(net cs).taps.seq ∧
    (∀ t b,(t,b)∈(build cs).val.modes ↔ modes cs t=b) := by
  rw [(tables h).2.2.2.2.1]
  constructor
  · simp [List.map_map,Function.comp_def]
  · intro t b
    constructor
    · intro m
      obtain ⟨i,_,e⟩ := List.mem_map.mp m
      cases e
      rfl
    · intro e
      exact List.mem_map.mpr ⟨t,(net cs).taps.every t,by rw [←e]⟩

theorem correct {cs : Raw} (h : Three cs) :
    (build cs).time≤cap cs.length ∧
    (build cs).val.taps=(net cs).taps.seq ∧
    (build cs).val.clocks=(net cs).clocks.seq ∧
    (build cs).val.guard=(net cs).guard ∧
    (∀ p q,(p,q)∈(build cs).val.wire ↔ (net cs).wire p=q) ∧
    (∀ t b,(t,b)∈(build cs).val.modes ↔ modes cs t=b) ∧
    (build cs).val.trace=trace cs := by
  obtain ⟨a,b,c,_,_,d⟩ := tables h
  exact ⟨polynomial h,a,b,c,(wire_table h).2.2.2.1,(mode_table h).2,d⟩

#print axioms polynomial
#print axioms correct
end MDBudget.Input
