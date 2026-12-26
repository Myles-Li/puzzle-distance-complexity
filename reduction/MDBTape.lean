-- SPDX-License-Identifier: MIT
import MDBDoor
/-!
每次访问都重新计算分段表。下式把这部分费用加回原有的分段读取和拼接费用。
全部操作都作用于实际有限表，不要求缓存命中。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid MDGrid.Tables
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2000
variable {I : Type} [DecidableEq I]

def render (P : I → Bill (List Word)) (past : Log I) : Log I → Bill (Log I)
  | [] => ⟨[],1⟩
  | (i,t)::cs =>
    let u := Tape.seen i past
    let p := P i
    let v := Tape.fetch u.out p.val
    let z := render P ((i,t)::past) cs
    let y := Tape.prepend i v.out ⟨z.val,z.time⟩
    ⟨y.out,y.time+u.time+v.time+2+p.time⟩

theorem render_ok (P : I → Bill (List Word)) (Q : Tape.Plans I) (past cs : Log I)
    (k : Nat) (cap : ∀ i,(P i).val=Q i ∧ (P i).time≤k) :
    (render P past cs).val=(Tape.applyAll Q past cs).out ∧
    (render P past cs).time≤(Tape.applyAll Q past cs).time+k*cs.length := by
  induction cs generalizing past with
  | nil => simp [render,Tape.applyAll]
  | cons x cs ih =>
    obtain ⟨i,t⟩ := x
    have localOK := cap i
    have r := ih ((i,t)::past)
    rw [render,Tape.applyAll,List.length_cons,Nat.mul_succ]
    simp only [localOK.1,(Tape.prepend_spec _ _ _).1,(Tape.prepend_spec _ _ _).2,r.1,true_and]
    omega

def finish (n : Nat) (l : Log I) : Bill (List Arrow.Dir) :=
  let e := Bill.each (fun i => Bill.one (Prod.snd i)) l
  let u := surround e.val
  let t := Bill.each (fun x => Bill.one (Arrow.read (turn n x.1) (turn n x.2))) u
  ⟨t.val,e.time+2*e.val.length+4+t.time⟩

theorem finish_ok (n : Nat) (l : Log I) :
    (finish n l).val=Arrow.toList n (surround (edges l)) ∧
    (finish n l).time=6*l.length+10 := by
  rw [finish]
  dsimp only
  rw [Bill.each_uniform (fun i => Bill.one (Prod.snd i)) l 1 (fun _ _ => rfl),
      Bill.each_uniform (fun x : Cell × Cell => Bill.one
        (Arrow.read (turn n x.1) (turn n x.2))) _ 1 (fun _ _ => rfl)]
  simp only [Bill.each_val,List.length_map,surround_length]
  exact ⟨rfl,by omega⟩

variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
    {ρ : T → Bool} {xs : List (MDFlow.Port T C)}

def paint (b : Data N) (paid : Bool) (l : Journal N) :=
  (render (plan N b paid l) [] l).bind (finish (layout N).n)

def traced (ρ : T → Bool) (xs : List (MDFlow.Port T C)) :=
  Tape.produce (RouteBook.plans (layout N) N.guard (fixtures N) (ρ N.guard)
    (calls N ρ xs)) (calls N ρ xs)

theorem traced_length (v : MDFlow.Valid N ρ xs) :
    (traced N ρ xs).length+2=size N+(if ρ N.guard then 2 else 0) := by
  have h := (Script.send_ok N v).2.1
  change (surround (edges (traced N ρ xs))).length=_ at h
  rw [surround_length,edges,List.length_map] at h
  exact h

def directions (ρ : T → Bool) (xs : List (MDFlow.Port T C)) :=
  Arrow.toList (layout N).n (Script.send N ρ xs)

theorem paint_ok (v : MDFlow.Valid N ρ xs) :
    (paint N (spec N) (ρ N.guard) (calls N ρ xs)).val=directions N ρ xs ∧
    (paint N (spec N) (ρ N.guard) (calls N ρ xs)).time ≤
      700*((size N+1)*(size N+1)) := by
  let l := calls N ρ xs
  let q := RouteBook.plans (layout N) N.guard (fixtures N) (ρ N.guard) l
  have small : l.length≤size N := Nat.le_trans (Nat.le_of_eq (calls_short N v).1)
    (Nat.le_of_succ_le (requests N))
  have cap (i) : (plan N (spec N) (ρ N.guard) l i).val=q i ∧
      (plan N (spec N) (ρ N.guard) l i).time≤7*size N+660 := by
    have p := plan_ok N (ρ N.guard) l i
    exact ⟨p.1,by omega⟩
  have r := render_ok (plan N (spec N) (ρ N.guard) l) q [] l _ cap
  have rd : (render (plan N (spec N) (ρ N.guard) l) [] l).val=traced N ρ xs := r.1
  have st := Script.printing_time N v
  change (Tape.applyAll q [] l).time≤(2*size N+5)*size N+size N+3 at st
  have ml := Nat.mul_le_mul_left (7*size N+660) small
  have len := traced_length N v
  have z := Nat.zero_le (size N*size N)
  change (paint N (spec N) (ρ N.guard) l).val=_ ∧ (paint N (spec N) (ρ N.guard) l).time≤_
  simp only [paint,Bill.bind,rd,(finish_ok _ _).1,(finish_ok _ _).2]
  refine ⟨rfl,?_⟩
  have recTime := r.2
  simp only [Nat.add_mul,Nat.mul_succ,Nat.one_mul,Nat.mul_assoc] at ml recTime st ⊢
  split at len <;> omega

def rescue (b : Data N) (ρ : T → Bool) (xs : List (MDFlow.Port T C)) :=
  (series N b ρ xs).bind (paint N b (ρ N.guard))

theorem rescue_ok (v : MDFlow.Valid N ρ xs) :
    (rescue N (spec N) ρ xs).val=directions N ρ xs ∧
    (rescue N (spec N) ρ xs).time ≤ 721*((size N+1)*(size N+1)) := by
  have h := series_ok N v
  have p := paint_ok N v
  simp only [rescue,Bill.bind,h.1]
  have z : 0 < (size N+1)*(size N+1) := Nat.mul_pos (Nat.succ_pos (size N)) (Nat.succ_pos (size N))
  exact ⟨p.1,by omega⟩

#print axioms render_ok
#print axioms rescue_ok


end MDBudget.Output
