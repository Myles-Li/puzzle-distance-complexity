-- SPDX-License-Identifier: MIT
import GridReverse

/-!
制完管之后只存保留三种有限记录。每种记录内都是整数、真值和路径表，
不存任何函数或待调用的工厂。每管取一次，双端印刷只读取记录。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost Upper.Forge
variable {n m j : Nat} {k : Kit} {w : Wires m} {β : Pos n}

namespace StaticPrint
open Upper Upper.Pipe Upper.Units Upper.Corner Upper.Diagonal

inductive Plate where
  | simple (s : List Hop)
  | arm (e : Int) (i : Bool) (s : List Hop)
  | gate (o : Cell) (i z : Bool) (l r : List Hop)

def rodPlate : Rod k j → Plate
  | .empty _ => .simple []
  | .ordinary _ _ wire _ _ => .simple wire
  | .marked u _ t => .gate (u.anchor k.size) u.cut.axis u.z (t.wire false) (t.wire true)

def plate (a : Factory k) (j : Nat) : Plate :=
  if j=k.P then .simple a.center.wire else
  if j=k.Q false then .arm (k.plan.tip false) false (a.head false).wire else
  if j=k.Q true then .arm (k.plan.tip true) true (a.head true).wire else
  rodPlate (a.rod j)

def Plate.units (b : Bool) : Plate → Net
  | .simple s => net s
  | .arm e i s => branch e i false s
  | .gate o i z l r =>
    let v := flipBit b z
    mirror i ((net l ++ net r) ++ center o v v)

theorem plate_eq (a : Factory k) (j : Nat) (b : Bool) :
    (plate a j).units b = printBank a b j := by
  unfold plate printBank
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases a.rod j <;> rfl

def Plate.mass : Plate → Nat
  | .simple s => s.length
  | .arm _ _ s => s.length+5
  | .gate _ _ _ l r => l.length+r.length+3

theorem Plate.uniform (u : Plate) (b : Bool) : (u.units b).length = u.mass := by
  cases u <;> simp [units,net,branch,mirror,surround,Corner.extras,shell,capMarks,
      Corner.leaves,center,extra,mass,Nat.add_assoc]

def content : List Plate → Nat
  | [] => 0
  | x::xs => x.mass + content xs

def roll (b : Bool) : List Plate → List Mark
  | [] => []
  | x::xs => boxes (x.units b) ++ roll b xs

theorem roll_eq (a : Family w k n) (b : Bool) (js : List Nat)
    (sub : ∀ j, j ∈ js → j ∈ k.ids) :
    let ink := (a.forInput (opposite a.seed b)).bank none
    let xs := js.map (plate a.factory)
    roll b xs = collectMarks ink js ∧ (collectMarks ink js).length = content xs := by
  induction js with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have step := ih (fun i h => sub _ (by simp [h]))
    have atJ := (plate_eq a.factory j b).trans (printBank_eq a b (sub _ (by simp)))
    have size := (plate a.factory j).uniform b
    rw [atJ] at size
    simp only [List.map_cons,roll,atJ,collectMarks,step.1,List.length_append,content,
      box_length _ (fun _ => solid _ _),size,step.2,and_self]

#print axioms plate_eq
#print axioms Plate.uniform
#print axioms roll_eq
end StaticPrint

namespace StaticPrint

structure Batch where
  n : Nat
  origin : Pos n
  offset : Nat
  plates : List Plate

def batch (a : Family w k n) (β : Pos n) : Batch :=
  ⟨n,β,basic k 0,k.ids.map (plate a.factory)⟩

theorem roll_all (a : Family w k n) (β : Pos n) (b : Bool) :
    roll b (batch a β).plates = (a.kit (opposite a.seed b)).all ∧
    (a.kit (opposite a.seed b)).all.length = content (batch a β).plates :=
  roll_eq a b k.ids (fun _ h => h)

theorem batch_size (a : Family w k n) (home : emb β = corner0) :
    (batch a β).plates.length ≤ content (batch a β).plates ∧
    4*content (batch a β).plates ≤ n*n := by
  have eq := (roll_all a β false).2
  rw [← eq]
  change (k.ids.map (plate a.factory)).length ≤ _ ∧ _
  rw [List.length_map]
  exact ⟨(a.ready _).used_all,(a.ready _).count_all home⟩

namespace Batch

def endpoint (t : Batch) (b : Bool) : Board t.n :=
  transform (board t.origin (roll b t.plates))

def record (t : Batch) : Offer :=
  ⟨t.n,turn t.origin,6*content t.plates+t.offset,
    Offer.format (t.endpoint false) (t.endpoint true) (locations t.n)⟩

end Batch

theorem endpoint_eq (a : Family w k n) (β : Pos n) (b : Bool) :
    (batch a β).endpoint b = transform (a.input β (opposite a.seed b)) := by
  unfold Batch.endpoint
  rw [(roll_all a β b).1,(a.ready _).draw_all]
  rfl

theorem record_eq (a : Family w k n) (home : emb β = corner0) (seed : a.seed = zeros m) :
    (batch a β).record = save (a.panel home) := by
  have price : 6*content (batch a β).plates+(batch a β).offset = a.K := by
    rw [← (roll_all a β false).2,← a.no_sort (opposite a.seed false)]
    change 6*_ + basic k 0 = _
    simp only [basic,Nat.mul_zero,Nat.zero_add]
  unfold Batch.record
  rw [price,endpoint_eq,endpoint_eq,seed]
  rfl

#print axioms roll_all
#print axioms batch_size
#print axioms endpoint_eq
#print axioms record_eq
end StaticPrint

end Grid
