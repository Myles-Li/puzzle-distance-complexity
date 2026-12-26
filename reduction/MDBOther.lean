-- SPDX-License-Identifier: MIT
import MDBAccept
/-!
排除一条已给方向串。先检验这条串是否真能解盘且长度等于曼哈顿和，
再核对新见证不同和同长。非法输入或给错指定串时接受数为零。
-/
namespace MDBudget.Raster
open MDVisit MDJoin MDJoin.Arrow ClearRows Belt.Reversed
open MDFlow.Bip (Card transfer)
open DirectedTRVB
set_option maxHeartbeats 2300000
set_option maxRecDepth 5200
variable {n : Nat} {a : Array Nat} {X : Normal n} {ds : List Dir}

section Erase
variable {A : Type} [DecidableEq A] {s : A}

theorem keep_eq (l : List A) (h : s∉l) :
    l.filter (fun t => decide (t≠s))=l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have d : i≠s := fun e => h (List.mem_cons.mpr (.inl e.symm))
    have t : s∉l := fun m => h (List.mem_cons_of_mem _ m)
    rw [List.filter_cons,if_pos (decide_eq_true d),ih t]

theorem minus_one (l : List A) (h : Apart l) (m : s∈l) :
    (l.filter (fun t => decide (t≠s))).length+1=l.length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    have t : s=i ∨ s∈l := List.mem_cons.mp m
    rcases t with e|e
    · subst i
      rw [List.filter_cons,if_neg (by simp),keep_eq l h.1,List.length_cons]
    have d : i≠s := fun z => h.1 (z.symm ▸ e)
    rw [List.filter_cons,if_pos (decide_eq_true d),List.length_cons,List.length_cons]
    exact congrArg Nat.succ (ih h.2 e)

theorem remove_one {P : A → Prop} {k : Nat} (u : Card P (k+1)) (p : P s) :
    Card (fun t => P t ∧ t≠s) k := by
  obtain ⟨l,h,e,t⟩ := u
  have w := minus_one l h ((e s).mpr p)
  refine ⟨_,MDFlow.apart_keep h (fun x => decide (x≠s)),?_,Nat.succ.inj (w.trans t)⟩
  intro x
  simp [List.mem_filter,e]

end Erase

def diff : List Dir → List Dir → Bill Bool
  | [],[] => .one false
  | [],_::_ | _::_,[] => .one true
  | i::xs,j::ys =>
    if i=j then
      let u := diff xs ys
      ⟨u.val,u.time+1⟩
    else .one true

theorem diff_ok (u v : List Dir) :
    ((diff u v).val=true ↔ u≠v) ∧ (diff u v).time≤u.length+1 := by
  induction u generalizing v with
  | nil => cases v <;> simp [diff,Bill.one]
  | cons i xs ih =>
    cases v with
    | nil => simp [diff,Bill.one]
    | cons j ys =>
      by_cases e : i=j
      · subst j
        simpa [diff] using And.intro (ih ys).1 (Nat.succ_le_succ (ih ys).2)
      simp [diff,e,Bill.one]

def other (n : Nat) (a : Array Nat) (ds : List Dir) (v : List (Bool × Bool)) : Bill Bool :=
  let p := check n a none ds
  let q := Bill.each (fun t => Bill.one (Test.symbol t)) v
  let r := check n a none q.val
  let d := diff q.val ds
  ⟨p.val && r.val && d.val,p.time+q.time+r.time+d.time+2⟩

theorem other_val (v : List (Bool × Bool)) :
    (other n a ds v).val=true ↔
      (check n a none ds).val=true ∧ (accept n a none v).val=true ∧ v.map Test.symbol≠ds := by
  simp only [other,accept,Bill.bind,Bool.and_eq_true,(diff_ok _ _).1,
    Bill.each_val,Bill.one,and_assoc]

theorem other_time (n : Nat) (a : Array Nat) (ds : List Dir) (v : List (Bool × Bool)) :
    (other n a ds v).time≤32*a.size+5*ds.length+8*v.length+36 := by
  have p := check_time n a none ds
  let t := Bill.each (fun x => Bill.one (Test.symbol x)) v
  have q : t.time=2*v.length+1 :=
    Bill.each_uniform (fun x => Bill.one (Test.symbol x)) v 1 (fun _ _ => rfl)
  have l : t.val.length=v.length := by rw [show t.val=_ from Bill.each_val _ _,List.length_map]
  have r := check_time n a none t.val
  have d := (diff_ok t.val ds).2
  change (check n a none ds).time+t.time+(check n a none t.val).time+
    (diff t.val ds).time+2≤_
  omega

theorem other_bad (h : (check n a none ds).val=false) :
    Card (fun v => (other n a ds v).val=true) 0 :=
  ⟨[],trivial,by intro v;simp [other_val,h],rfl⟩

theorem other_count {k : Nat} (full : Belt.Solid n X) (p : Packed n X a)
    (run : Moves n X ds (rowGoal n)) (len : ds.length=Geo.score n X)
    (num : Manhattan n X=k+1) :
    Card (fun v => (other n a ds v).val=true) k := by
  have valid : (check n a none ds).val=true := (check_valid full p none ds).1.mpr ⟨run,len⟩
  have t := accept_count full p none
  change Card _ (Manhattan n X) at t
  rw [num] at t
  have b : (accept n a none (ds.map Test.bits)).val=true := by
    rw [accepted full p,List.map_map,List.length_map]
    simp [Function.comp_def,Test.bits_ok,run,len,wanted]
  have e (v : List (Bool × Bool)) : v.map Test.symbol=ds ↔ v=ds.map Test.bits := by
    constructor
    · intro h
      rw [←h,List.map_map]
      simp [Function.comp_def,Test.symbol_ok]
    intro h
    rw [h,List.map_map]
    simp [Function.comp_def,Test.bits_ok]
  have q : (fun v => (other n a ds v).val=true)=
      (fun v => (accept n a none v).val=true ∧ v≠ds.map Test.bits) := by
    funext v
    apply propext
    simp only [other_val,valid,true_and]
    exact and_congr_right (fun _ => not_congr (e v))
  rw [q]
  exact remove_one t b

#print axioms remove_one
#print axioms other_time
#print axioms other_count
#print axioms other_bad
end MDBudget.Raster
