-- SPDX-License-Identifier: MIT
-- 前 q 位保持原意，尾部增加 2r 个控制位。负编号的三个余数类分配给原变量、门和拆句变量。
import LoopQInput
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}

def width (q r : Nat) := q+2*r
abbrev Word (m : Nat) := Fin m → Bool
def mark (r j : Nat) := decide (r≤j)
def low (r : Nat) (i : Fin q) : Fin (width q r) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right q (2*r))⟩
def high (q : Nat) (j : Fin (2*r)) : Fin (width q r) := ⟨q+j.val,Nat.add_lt_add_left j.isLt q⟩
def read (y : Word (width q r)) (i : Fin q) := y (low r i)
def token (y : Word (width q r)) (j : Nat) :=
  if h : j<2*r then y (high q ⟨j,h⟩) else false
def Active (y : Word (width q r)) := ∀ j, j<2*r → token y j=mark r j

def plug (r : Nat) (x : Word q) (i : Fin (width q r)) :=
  if h : i.val<q then x ⟨i.val,h⟩ else mark r (i.val-q)

theorem read_plug (r : Nat) (x : Word q) : read (plug r x)=x := by
  funext i
  simp [read,low,plug,i.isLt]

theorem plug_active (r : Nat) (x : Word q) : Active (plug r x) := by
  intro j h
  rw [token,dif_pos h,plug,dif_neg (by simp [high]; omega)]
  simp [high,show q+j-q=j by omega]

theorem active_plug (y : Word (width q r)) :
    Active y ↔ y=plug r (read y) := by
  constructor
  · intro a
    funext i
    rw [plug]
    split
    · exact congrArg y (Fin.ext rfl)
    next h =>
      have w := i.isLt
      unfold width at w
      have u : i.val-q<2*r := by omega
      have t := a _ u
      rw [token,dif_pos u] at t
      have z : high q (r:=r) ⟨i.val-q,u⟩=i := Fin.ext (by simp [high]; omega)
      rw [z] at t
      exact t
  intro h
  have t := plug_active r (read y)
  exact h.symm ▸ t

theorem plug_inj (r : Nat) {x z : Word q} (h : plug r x=plug r z) : x=z := by
  exact (read_plug r x).symm.trans ((congrArg read h).trans (read_plug r z))

def orig (q r : Nat) (z : Int) :=
  if z<0 then 3*z else if z<q then z else z+2*(r:Int)
def flag (j : Nat) : Int := -3*(j:Int)-1
def helper (j : Nat) : Int := -3*(j:Int)-2
def guardBit (q j : Nat) : Int := ↑(q+j)
def liftLit (q r : Nat) (p : Literal) : Literal := (orig q r p.1,p.2)

theorem orig_inj (q r : Nat) {a b : Int} (e : orig q r a=orig q r b) : a=b := by
  unfold orig at e
  split at e <;> split at e <;> try split at e
  all_goals try split at e
  all_goals omega

theorem orig_low (r : Nat) (i : Fin q) : orig q r i.val=(i.val : Int) := by
  unfold orig
  split <;> try split
  all_goals omega

def test (q r j : Nat) : Clause :=
  [(flag j,false),(guardBit q j,!(mark r j)),(flag (j+1),true)]

def guards (q r : Nat) : Nat → Raw
  | 0 => [[(flag 0,true)]]
  | k+1 => test q r k :: guards q r k

def left (q r k : Nat) (c : Clause) : Clause :=
  (flag (2*r),false)::(helper k,true)::(c.take 1).map (liftLit q r)

def right (q r k : Nat) (c : Clause) : Clause :=
  (helper k,false)::(c.drop 1).map (liftLit q r)

def body (q r : Nat) : Nat → Raw → Raw
  | _,[] => []
  | k,c::cs => left q r k c :: right q r k c :: body q r (k+1) cs

def wrap (cs : Raw) (q r : Nat) : Raw :=
  guards q r (2*r) ++ body q r 0 cs

theorem guards_spec (q r k : Nat) :
    Three (guards q r k) ∧ (guards q r k).length=k+1 := by
  induction k with
  | zero =>
    refine ⟨?_,rfl⟩
    intro c m
    simp [guards] at m
    subst c
    decide
  | succ k ih =>
    rw [guards,List.length_cons,ih.2]
    refine ⟨?_,rfl⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_refl _
    exact ih.1 c m

theorem body_len (cs : Raw) (q r k : Nat) : (body q r k cs).length=2*cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    rw [body,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem body_three {cs : Raw} (h : Three cs) (q r k : Nat) : Three (body q r k cs) := by
  induction cs generalizing k with
  | nil => exact fun _ m => nomatch m
  | cons c cs ih =>
    have d := h c (List.mem_cons_self _ _)
    intro f m
    rw [body,List.mem_cons,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · cases c <;> simp [left]
    · cases c <;> simp [right] at d ⊢ <;> omega
    exact ih (fun t mt => h t (List.mem_cons_of_mem _ mt)) _ f m

theorem three {cs : Raw} (h : Three cs) (q r : Nat) : Three (wrap cs q r) := by
  intro c m
  exact (mem_cat.mp m).elim ((guards_spec q r _).1 c) (body_three h q r _ c)

theorem length (cs : Raw) (q r : Nat) :
    (wrap cs q r).length=2*cs.length+2*r+1 := by
  rw [wrap,List.length_append,(guards_spec q r _).2,body_len]
  omega

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.active_plug
#print axioms LoopLock.Quant.Guard.three
#print axioms LoopLock.Quant.Guard.length

