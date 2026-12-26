-- SPDX-License-Identifier: MIT
-- 以边长 17 的小方块为单位建立 U 线。每块至多一根横线、一根竖线。
import MDKeys
namespace MDGrid
open DirectedTRVB MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem last_branch (i : Pin T C) (b : Bool) : (xpos N i b,31) ∈ branch N i b :=
  List.mem_cons_of_mem _ (mem_cat.mpr (.inr (by simp)))

def endPin (e : Pin T C) (b : Bool) := if b then e else N.wire e

theorem wire_inj {a b : Pin T C} (h : N.wire a = N.wire b) : a=b :=
  (N.left a).symm.trans ((congrArg N.reverse h).trans (N.left b))

theorem wire_pin (e : Pin T C) (b : Bool) : col N e b = column N (endPin N e b) b :=
  by cases b <;> rfl

theorem col_inj {i j : Pin T C} {b d : Bool} (eq : col N i b=col N j d) :
    i=j ∧ b=d := by
  rw [wire_pin,wire_pin] at eq
  have e : xpos N (endPin N i b) b=xpos N (endPin N j d) d := by unfold xpos; rw [eq]
  have hb := last_branch N (endPin N i b) b
  rw [e] at hb
  obtain ⟨same,rfl⟩ := branch_only N hb (last_branch _ _ _)
  refine ⟨?_,rfl⟩
  cases b
  · exact wire_inj N same
  exact same

theorem row_inj {i j : Pin T C} (eq : row N i=row N j) : i=j :=
  (col_inj N eq).1

theorem span_ne (e : Pin T C) : col N e true ≠ col N e false :=
  fun eq => Bool.noConfusion (col_inj N eq).2

theorem col_lt (e : Pin T C) (b : Bool) : col N e b < width N := by
  have s := (branch_fit N (last_branch N (endPin N e b) b)).2.1
  change xpos N (endPin N e b) b < _ at s
  unfold xpos at s
  rw [wire_pin]; omega

theorem row_lt (e : Pin T C) : row N e < width N := col_lt N _ _

theorem out_pos (e : Pin T C) : 0 < col N e true := by
  have k := col_inj N (i:=e) (j:=N.reverse none) (b:=true) (d:=false)
  have zero : col N (N.reverse none) false=0 := by
    simp [col,N.right,column,head,MDGrid.owner,slot]
  have ne : col N e true ≠ 0 := fun z => Bool.noConfusion (k (z.trans zero.symm)).2
  omega

abbrev Block := Nat × Nat
def block (x : Crossing N) : Block :=
  (col N x.val.2.1 x.val.2.2,row N x.val.1)

theorem block_inj {x y : Crossing N} (eq : block N x=block N y) : x=y :=
  Subtype.eq (Prod.ext (row_inj N (congrArg Prod.snd eq))
    (Prod.ext (col_inj N (congrArg Prod.fst eq)).1 (col_inj N (congrArg Prod.fst eq)).2))

inductive Rail (T C : Type) where
  | v (e : Pin T C) (b : Bool) (k : Nat)
  | h (e : Pin T C) (k : Nat)
  deriving DecidableEq

namespace Rail
def owner : Rail T C → Pin T C
  | .v e _ _ | .h e _ => e

def vertical : Rail T C → Bool
  | .v .. => true
  | .h .. => false

def atBlock : Rail T C → Block
  | .v e b k => (col N e b,k)
  | .h e k => (k,row N e)

def Legal : Rail T C → Prop
  | .v e _ k => k ≤ row N e
  | .h e k => between (col N e true) k (col N e false)

def seat (x : Crossing N) : Bool → Rail T C
  | false => .h x.val.1 (col N x.val.2.1 x.val.2.2)
  | true => .v x.val.2.1 x.val.2.2 (row N x.val.1)

theorem seat_at (x : Crossing N) (b : Bool) : atBlock N (seat N x b) = block N x :=
  by cases b <;> rfl

theorem seat_legal (x : Crossing N) (b : Bool) : Legal N (seat N x b) := by
  cases b with
  | false => exact x.property.2
  | true => exact Nat.le_of_lt x.property.1

theorem seat_owner (x : Crossing N) (b : Bool) : (seat N x b).owner=source N (x,b) :=
  by cases b <;> rfl

theorem named {a : Rail T C} {x : Crossing N} (h : atBlock N a=block N x) :
    a=seat N x a.vertical := by
  cases a with
  | v e b k =>
    obtain ⟨u,v⟩ := Prod.mk.inj h
    obtain ⟨i,j⟩ := col_inj N u
    rw [i,j,v]; rfl
  | h e k =>
    obtain ⟨u,v⟩ := Prod.mk.inj h
    rw [row_inj N v,u]; rfl

theorem bound {a : Rail T C} (h : Legal N a) :
    (atBlock N a).1 < width N ∧ (atBlock N a).2 < width N := by
  cases a with
  | v e b k => exact ⟨col_lt N e b,Nat.lt_of_le_of_lt h (row_lt N e)⟩
  | h e k =>
    refine ⟨?_,row_lt N e⟩
    have := col_lt N e true
    have := col_lt N e false
    change k < width N
    unfold Legal between at h
    omega

end Rail
end MDGrid

