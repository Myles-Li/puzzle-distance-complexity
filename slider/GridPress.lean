-- SPDX-License-Identifier: MIT
import GridPlate
import ActivationCost

/-!
从已制管的有限路径表到输出的操作计数。采用 Upper.Effort.Meter。
一次列表访问、记录读取、固定大小记录的构造或复制、整数坐标比较
各按常数计。整数运算按字计。费用不包括生成输入的制管路径。
-/
namespace Grid
namespace StaticPrint
open TileCharge Physical PuzzleLogic SwitchCost Upper.Effort
open Upper Upper.Pipe Upper.Corner Upper.Diagonal

theorem split_boxes (xs ys : Parts) : boxes (xs ++ ys) = boxes xs ++ boxes ys := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u <;> simp [boxes,ih]

theorem flip_boxes (xs : Parts) (i : Bool) :
    boxes (mirror i xs) = (boxes xs).map (flipMark i) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    unfold mirror at *
    cases u <;> simp [flipUnit,boxes,ih]

def hops (i : Bool) : List Hop → Meter (List Mark)
  | [] => ⟨[],1⟩
  | u::s =>
    let v := hops i s
    ⟨flipMark i u.m :: v.out,v.cost+4⟩

theorem hops_eq (i : Bool) (s : List Hop) :
    (hops i s).out = (boxes (net s)).map (flipMark i) ∧
    (hops i s).out.length = s.length ∧ (hops i s).cost = 4*s.length+1 := by
  induction s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons u s ih =>
    simp only [hops,net_cons,boxes,List.map_cons,List.length_cons,ih.1,ih.2.2]
    have eq := ih.2.1
    rw [ih.1] at eq
    exact ⟨rfl,by rw [eq],by omega⟩

def rim (o : Cell) (i z : Bool) :=
  [flipMark i (leaf o false),flipMark i (leaf o true),flipMark i (bridge o z)]

def stamp (b : Bool) : Plate → Meter (List Mark)
  | .simple s => hops false s
  | .arm e i s =>
    let a := hops i s
    ⟨a.out ++ capMarks e i,a.cost+3*a.out.length+50⟩
  | .gate o i z l r =>
    let a := hops i l
    let c := hops i r
    ⟨a.out ++ (c.out ++ rim o i (flipBit b z)),a.cost+c.cost+3*(a.out.length+c.out.length)+50⟩

theorem stamp_eq (b : Bool) (x : Plate) :
    (stamp b x).out = boxes (x.units b) ∧ (stamp b x).out.length = x.mass ∧
    (stamp b x).cost ≤ 20*x.mass+1 := by
  cases x with
  | simple s =>
    have h := hops_eq false s
    refine ⟨?_,h.2.1,?_⟩
    · change (hops false s).out = boxes (net s)
      rw [h.1]
      exact List.map_id _
    change (hops false s).cost ≤ 20*s.length+1
    rw [h.2.2]
    omega
  | arm e i s =>
    obtain ⟨eq,size,cost⟩ := hops_eq i s
    simp only [stamp,List.length_append,size,cost,Plate.mass]
    refine ⟨?_,rfl,by omega⟩
    change (hops i s).out ++ capMarks e i = boxes (Upper.Corner.branch e i false s)
    rw [eq,Upper.Corner.branch,split_boxes,flip_boxes]
    rfl
  | gate o i z l r =>
    obtain ⟨eq,size,cost⟩ := hops_eq i l
    obtain ⟨eq',size',cost'⟩ := hops_eq i r
    simp only [stamp,List.length_append,size,size',cost,cost',Plate.mass]
    refine ⟨?_,?_,by omega⟩
    · simp only [eq,eq',Plate.units,flip_boxes,split_boxes,List.map_append,
        List.append_assoc,center,extra,if_pos rfl]
      rfl
    simp [rim,Nat.add_assoc]

#print axioms hops_eq
#print axioms stamp_eq
end StaticPrint

namespace StaticPrint
open TileCharge Upper.Effort

def engrave (b : Bool) : List Plate → Meter (List Mark)
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := stamp b x
    let t := engrave b xs
    ⟨a.out ++ t.out,a.cost+3*a.out.length+t.cost+3⟩

theorem engraved (b : Bool) (xs : List Plate) :
    (engrave b xs).out = roll b xs ∧ (engrave b xs).out.length = content xs ∧
    (engrave b xs).cost ≤ 23*content xs+4*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨head,len,price⟩ := stamp_eq b x
    simp only [engrave,roll,List.length_append,len,ih.2.1,List.length_cons,content]
    exact ⟨by rw [head,ih.1],True.intro,by have := ih.2.2; omega⟩

theorem Batch.price_limit (t : Batch) (small : t.plates.length ≤ content t.plates)
    (bound : 4*content t.plates ≤ t.n*t.n) (b : Bool) :
    4*(engrave b t.plates).out.length ≤ t.n*t.n ∧ (engrave b t.plates).cost ≤ 7*(t.n*t.n)+1 := by
  obtain ⟨_,len,price⟩ := engraved b t.plates
  omega

#print axioms engraved
#print axioms Batch.price_limit
end StaticPrint

end Grid
