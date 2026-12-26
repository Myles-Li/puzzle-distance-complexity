-- SPDX-License-Identifier: MIT
-- 保留来源表的计时并构造直积。每条记录只携带常数个字段。
import MDFBipBudget
import MDFLift
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip DirectedTRVB
open MDBudget.Input (mapB map_ok append append_ok collect collect_time collect_val)
variable {A B C : Type}

def mapP (f : A → B) (x : Bill (List A)) := x.bind (mapB f)

theorem mapP_ok (f : A → B) (x : Bill (List A)) :
    (mapP f x).val=x.val.map f ∧
    (mapP f x).time=x.time+2*x.val.length+2 := by
  dsimp only [mapP,Bill.bind]
  rw [(map_ok _ _).1,(map_ok _ _).2]
  exact ⟨rfl,by omega⟩

def catP (x y : Bill (List A)) : Bill (List A) :=
  let z := append x.val y.val
  ⟨z.val,x.time+y.time+z.time+1⟩

theorem catP_ok (x y : Bill (List A)) :
    (catP x y).val=x.val++y.val ∧
    (catP x y).time=x.time+y.time+x.val.length+2 := by
  dsimp only [catP]
  rw [(append_ok _ _).1,(append_ok _ _).2]
  exact ⟨rfl,by omega⟩

def cross (xs : List A) (ys : List B) :=
  gather (fun x => ys.map (Prod.mk x)) xs

theorem cross_len (xs : List A) (ys : List B) :
    (cross xs ys).length=ys.length*xs.length :=
  len_gather _ (fun _ => List.length_map _ _)

theorem cross_map (f : A → C) (xs : List A) (ys : List B) :
    cross (xs.map f) ys=(cross xs ys).map (fun p => (f p.1,p.2)) := by
  unfold cross
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,gather,gather,List.map_append,ih,List.map_map]
    rfl

def prodP (x : Bill (List A)) (y : Bill (List B)) : Bill (List (A × B)) :=
  let w := collect (fun a => mapB (Prod.mk a) y.val) x.val
  ⟨w.val,x.time+y.time+w.time+1⟩

def prodCost (a b : Nat) := (3*b+3)*a+2

theorem prodP_ok (x : Bill (List A)) (y : Bill (List B)) :
    (prodP x y).val=cross x.val y.val ∧
    (prodP x y).time≤x.time+y.time+prodCost x.val.length y.val.length := by
  have z := collect_time (fun a => mapB (Prod.mk a) y.val) x.val (3*y.val.length+1)
    (by intro a _;rw [(map_ok _ _).1,(map_ok _ _).2,List.length_map];omega)
  rw [Nat.add_assoc _ 1 2,show (1:Nat)+2=3 from rfl] at z
  dsimp only [prodP,prodCost]
  rw [collect_val]
  exact ⟨congrArg (fun f => gather f x.val) (funext fun a => (map_ok _ _).1),by omega⟩

theorem pair_ok (x : Bill (List A)) (y : Bill (List B)) (a : Enum A) (b : Enum B)
    (u : x.val=a.seq) (v : y.val=b.seq) :
    (prodP x y).val=(pairs a b).seq ∧
    (prodP x y).time≤x.time+y.time+prodCost a.seq.length b.seq.length := by
  obtain ⟨h,k⟩ := prodP_ok x y
  rw [u,v] at h k
  exact ⟨h,k⟩

#print axioms prodP_ok
end MDBudget.FromTriple
