-- SPDX-License-Identifier: MIT
import MDBMarker
/-!
输入仅含边长、按源顺序列出的输入名、普通或指定类型和一个方向串。
一次遍历方向，在固定的 2d+5 个标记槽上写位，再按输入顺序读取。
-/
namespace MDBudget.Marker
open MDFlow.Boolean MDJoin MDGrid DirectedTRVB
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 5000
variable {I J : Type}

def value (m : Array Bool) (i : Nat) := !(m.getD (2*i+2) false)

def collect (m : Array Bool) (j : Nat) : List I → Bill (List (I × Bool))
  | [] => .one []
  | x::xs =>
    let r := collect m (j+1) xs
    ⟨(x,value m j)::r.val,r.time+2⟩

def records (xs : List I) (f : I → Bool) := xs.map (fun i => (i,f i))

theorem timing (m : Array Bool) (j : Nat) (xs : List I) :
    (collect m j xs).time=2*xs.length+1 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect,ih,List.length_cons,Nat.mul_succ]

theorem recover [DecidableEq I] (m : Array Bool) (j : Nat) (xs : List I)
    (f : I → Bool) (h : Apart xs) (ok : ∀ i,i∈xs → value m (j+pos i xs)=f i) :
    (collect m j xs).val=records xs f := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    have a := ok x (List.mem_cons_self _ _)
    rw [pos,if_pos rfl,Nat.add_zero] at a
    have b (i) (u : i∈xs) : value m (j+1+pos i xs)=f i := by
      have w := ok i (List.mem_cons_of_mem _ u)
      have z : i≠x := fun e => h.1 (e ▸ u)
      rw [pos,if_neg z] at w
      rwa [show j+1+pos i xs=j+(pos i xs+1) by omega]
    simp only [collect,a,ih (j+1) h.2 b,records,List.map_cons]

def decode (n : Nat) (xs : List I) (extra : Bool) (ds : List Arrow.Dir) :
    Bill (Option (List (I × Bool))) :=
  let a := Probe.decode n (2*xs.length+5) ds
  let b := collect a.val (if extra then 1 else 0) xs
  ⟨if extra && value a.val 0 then none else some b.val,a.time+b.time+xs.length+3⟩

theorem decode_time (n : Nat) (xs : List I) (extra : Bool) (ds : List Arrow.Dir) :
    (decode n xs extra ds).time=2*ds.length+5*xs.length+11 := by
  simp only [decode,(Probe.decode_ok _ _ _).1,timing]
  omega

variable [DecidableEq I] [DecidableEq J]
theorem slot (F : MDFlow.Triple I J) (ds : List Arrow.Dir) (i : I) (k : Nat)
    (h : 2*pos i F.atoms.seq+2<k) :
    value (Probe.decode (Match.side (box F)) k ds).val (pos i F.atoms.seq)=restore F ds i := by
  let p := tapIndex (box F) (tag i)
  let n := Match.side (box F)
  have hk : p<k := by rw [show p=_ from offset F i]; exact h
  have e := (Probe.decode_ok n k ds).2.2 p hk
  have w := (Probe.decode_ok n (box F).taps.seq.length ds).2.2 p (tap_lt (box F) (tag i))
  have eq := Bool.eq_iff_iff.mpr (e.trans w.symm)
  rw [value,←offset F i]
  exact congrArg Bool.not eq

#print axioms slot
#print axioms decode_time
end MDBudget.Marker
