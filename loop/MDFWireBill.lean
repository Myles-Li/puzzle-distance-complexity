-- SPDX-License-Identifier: MIT
-- 把每段程序变成包含闭合边的显式表，再合并成全局置换表。
import MDFCodeBill
import MDFFlatten
namespace MDBudget.Input
open MDFlow MDScene MDFlow.Input
variable {A : Type}
set_option synthInstance.maxSize 2000

def linksB (p : A) : List A → A → Bill (List (A × A))
  | [],z => .one [(p,z)]
  | i::xs,z =>
    let w := linksB i xs z
    ⟨(p,i)::w.val,w.time+1⟩

theorem links_ok (p : A) (xs : List A) (z : A) :
    (linksB p xs z).val=links p xs z ∧
    (linksB p xs z).time=xs.length+1 ∧
    (linksB p xs z).val.length=xs.length+1 := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    rw [linksB,links]
    obtain ⟨a,b,c⟩ := ih i
    exact ⟨congrArg (List.cons (p,i)) a,congrArg Nat.succ b,congrArg Nat.succ c⟩

abbrev Edges (cs : Raw) := List (Base (T cs) (C cs) × Base (T cs) (C cs))

def tableB (cs : Raw) (k : Option (T cs)) : Bill (Edges cs) :=
  let c := codeB cs k
  let l := mapB some c.val
  let w := linksB (marker k) l.val (marker k)
  ⟨w.val,c.time+l.time+w.time+1⟩

def tableCost (m : Nat) := codeCost m+3*codeLen m+3

theorem table_ok {cs : Raw} (h : Three cs) (k : Option (T cs)) :
    (tableB cs k).val=(S cs).program.table k ∧
    (tableB cs k).time≤tableCost cs.length ∧
    (tableB cs k).val.length≤codeLen cs.length+1 := by
  obtain ⟨a,b,c⟩ := code_ok h k
  dsimp only [tableB]
  rw [(links_ok _ _ _).2.2,(links_ok _ _ _).1,(links_ok _ _ _).2.1,
      (map_ok _ _).1,(map_ok _ _).2,List.length_map,tableCost]
  exact ⟨by rw [a];rfl,by omega,by omega⟩

def wireB (cs : Raw) : Bill (Edges cs) :=
  (optionalB (tapsB cs)).bind (collect (tableB cs))

def wireCost (m : Nat) :=
  enumCost m+40*m+20+(tableCost m+codeLen m+3)*(20*m+10)+2

def wires (cs : Raw) := flatten (S cs).program (S cs).taps

theorem wire_ok {cs : Raw} (h : Three cs) :
    (wireB cs).val=wires cs ∧ (wireB cs).time≤wireCost cs.length := by
  obtain ⟨a,b⟩ := taps_ok h
  obtain ⟨u,v⟩ := optional_ok _ _ a
  have r : (S cs).taps.seq.length≤20*cs.length+9 := (linear h).1
  have f : (fun k => (tableB cs k).val)=(S cs).program.table :=
    funext (fun k => (table_ok h k).1)
  have s : (optional (S cs).taps).seq.length≤20*cs.length+10 := by
    rw [optional_size];omega
  have z := collect_time (tableB cs) (optional (S cs).taps).seq
      (tableCost cs.length+codeLen cs.length+1) (by
        intro k _
        obtain ⟨_,e,g⟩ := table_ok h k
        omega)
  rw [Nat.add_assoc _ 1 2,show (1:Nat)+2=3 from rfl] at z
  have y := Nat.mul_le_mul_left (tableCost cs.length+codeLen cs.length+3) s
  dsimp only [wireB,Bill.bind,wireCost]
  rw [u,v,collect_val,f]
  exact ⟨rfl,by omega⟩

theorem wiresLen (cs : Raw) : (wires cs).length=width cs :=
  flat_size (S cs).partition (S cs).taps (S cs).tests

#print axioms wire_ok
#print axioms wiresLen
end MDBudget.Input
