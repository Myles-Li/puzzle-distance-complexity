-- SPDX-License-Identifier: MIT
-- 枚举器序列由实际列表操作生成，证明字段在运行时消去。
import MDFScan
namespace MDBudget.Input
open MDFlow DirectedTRVB
variable {A B : Type}

def mapB (f : A → B) (l : List A) : Bill (List B) :=
  Bill.each (fun a => .one (f a)) l

theorem map_ok (f : A → B) (l : List A) :
    (mapB f l).val=l.map f ∧ (mapB f l).time=2*l.length+1 :=
  ⟨Bill.each_val _ _,Bill.each_uniform (fun a => .one (f a)) l 1 (by intros; rfl)⟩

def finiteB : (n : Nat) → Bill (List (Fin n))
  | 0 => .one []
  | n+1 =>
    let xs := finiteB n
    let ys := mapB Fin.succ xs.val
    ⟨0::ys.val,xs.time+ys.time+1⟩

theorem finite_ok (n : Nat) :
    (finiteB n).val=(finite n).seq ∧ (finiteB n).time=n*n+n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [finiteB,finite]
    simp only [(map_ok _ _).1,(map_ok _ _).2,ih.1,ih.2,finite_size]
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n]
    exact ⟨trivial,by omega⟩

def finiteWith {n : Nat} (x : Bill Nat) (h : x.val=n) : Bill (List (Fin n)) :=
  let f := finiteB x.val
  ⟨cast (congrArg (fun a => List (Fin a)) h) f.val,x.time+f.time+1⟩

theorem finiteWith_ok {n : Nat} (x : Bill Nat) (h : x.val=n) :
    (finiteWith x h).val=(finite n).seq ∧
    (finiteWith x h).time=x.time+n*n+n+2 := by
  subst n
  refine ⟨(finite_ok _).1,?_⟩
  dsimp only [finiteWith]
  rw [(finite_ok _).2]
  omega

def doubleB (x : Bill (List A)) : Bill (List (A × Bool)) :=
  x.bind (collect (fun a => .one [(a,false),(a,true)]))

theorem double_ok (x : Bill (List A)) (e : Enum A) (h : x.val=e.seq) :
    (doubleB x).val=(double e).seq ∧
    (doubleB x).time≤x.time+5*e.seq.length+2 := by
  dsimp only [doubleB,Bill.bind]
  rw [h,collect_val]
  have u := collect_time (fun a => .one [(a,false),(a,true)]) e.seq 3
    (fun _ _ => Nat.le_refl _)
  exact ⟨rfl,by omega⟩

def optionalB (x : Bill (List A)) : Bill (List (Option A)) :=
  let t := mapB some x.val
  ⟨none::t.val,x.time+t.time+1⟩

theorem optional_ok (x : Bill (List A)) (e : Enum A) (h : x.val=e.seq) :
    (optionalB x).val=(optional e).seq ∧
    (optionalB x).time=x.time+2*e.seq.length+2 := by
  dsimp only [optionalB]
  rw [h,(map_ok _ _).1,(map_ok _ _).2]
  exact ⟨rfl,by omega⟩

def unionB (x : Bill (List A)) (y : Bill (List B)) : Bill (List (Sum A B)) :=
  let a := mapB Sum.inl x.val
  let b := mapB Sum.inr y.val
  let u := append a.val b.val
  ⟨u.val,x.time+y.time+a.time+b.time+u.time+1⟩

theorem union_ok (x : Bill (List A)) (y : Bill (List B)) (a : Enum A) (b : Enum B)
    (h : x.val=a.seq) (k : y.val=b.seq) :
    (unionB x y).val=(union a b).seq ∧
    (unionB x y).time=x.time+y.time+3*a.seq.length+2*b.seq.length+4 := by
  dsimp only [unionB]
  rw [h,k,(append_ok _ _).1,(append_ok _ _).2]
  simp only [(map_ok _ _).1,(map_ok _ _).2,List.length_map]
  exact ⟨rfl,by omega⟩

#print axioms finiteWith_ok
#print axioms union_ok
end MDBudget.Input
