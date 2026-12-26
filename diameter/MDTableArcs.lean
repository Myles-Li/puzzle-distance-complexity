-- SPDX-License-Identifier: MIT
-- 每个原端口只需预取两个纵列号。顺序扫描求编号，保守按完整扫描上界收费。
import MDTableSpec
import MDTableArray
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

structure Arc where
  pin : Pin T C
  a : Nat
  b : Nat
  out_col : a=row N pin
  dest_col : b=col N pin false

def arc (i : Pin T C) : Arc N :=
  ⟨i,row N i,col N i false,rfl,rfl⟩

theorem Arc.eq (x : Arc N) : x=arc N x.pin := by
  cases x with
  | mk i a b u v => subst a; subst b; rfl

abbrev Arm := Arc N × Bool

def legCol (x : Arc N) (s : Bool) := if s then x.a else x.b

def collide (x y : Arc N) (s : Bool) :=
  x.a < y.a ∧ between x.a (legCol N y s) x.b

instance (x y : Arc N) (s : Bool) : Decidable (collide N x y s) := by
  unfold collide; infer_instance

theorem collides (x y : Arc N) (s : Bool) :
    collide N x y s ↔ hits N (x.pin,y.pin,s) := by
  cases s <;> simp [collide,hits,legCol,x.out_col,y.out_col,y.dest_col,x.dest_col,row]

structure Mark where
  port : Crossing N
  site : Block
  unit : MDVisit.Mount
  placed : site=block N port
  mounted : unit=crossMount N port

def mark (x : Crossing N) : Mark N := ⟨x,block N x,crossMount N x,rfl,rfl⟩

theorem Mark.eq (x : Mark N) : x=mark N x.port := by
  cases x with
  | mk p s u a b => subst s; subst u; rfl

def check (x y : Arc N) (s : Bool) : List (Mark N) :=
  if h : collide N x y s then
    let p : Crossing N := ⟨(x.pin,y.pin,s),(collides N x y s).mp h⟩
    [⟨p,(legCol N y s,x.a),
      ⟨center (legCol N y s) x.a,decide (x.b<x.a),!s⟩,
      by cases s <;> simp [p,block,legCol,y.out_col,y.dest_col,x.out_col,row],
      by cases s <;> simp [p,crossMount,legCol,x.out_col,x.dest_col,y.out_col,y.dest_col,west,row]⟩]
  else []

def tests (x y : Arc N) := check N x y false ++ check N x y true

def grid (xs : List (Arc N)) :=
  gather (fun x => gather (tests N x) xs) xs

/-- 首轮扫描取得长宽，构造原端口表并求各自的两列号。 -/
def headers : Bill (List (Arc N)) :=
  let l := (pins N).seq
  let m := l.length
  let h := Bill.each (fun i => (⟨arc N i,32*(m+1)⟩ : Bill (Arc N))) l
  ⟨h.val,h.time+32*(m+1)⟩

/-- 双重扫描，每对原端口试两种方向。每次只拼接零至两个定长记录。 -/
def allMarks (xs : List (Arc N)) : Bill (List (Mark N)) :=
  let m := xs.length
  ⟨grid N xs,128*(m*m+m+1)⟩

theorem header_list :
    (headers N).val=(pins N).seq.map (arc N) := Bill.each_val _ _

end MDGrid.Tables
