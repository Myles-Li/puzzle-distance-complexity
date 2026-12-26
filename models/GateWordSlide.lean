-- SPDX-License-Identifier: MIT
-- 真正滑步：保存从格子到目标编号的板面，以及当前空格。合法性从目标盘重放得到。
import GateWordPlay
namespace SizeGate.Word.Slide
open SlideCore SlideCore.Finishing
set_option maxHeartbeats 1300000
variable {n k b : Nat} {A B : Board} {x y : Cell}

abbrev Position := Board × Cell

def shift (x : Cell) : Bool → Bool → Cell
  | false,false => (x.1-1,x.2)
  | false,true  => (x.1+1,x.2)
  | true,false  => (x.1,x.2-1)
  | true,true   => (x.1,x.2+1)

theorem shift_complete (h : dist x y=1) : ∃ a d, shift x a d=y := by
  unfold dist at h
  by_cases u : x.1<y.1
  · exact ⟨false,true,Prod.ext (by simp [shift]; omega) (by simp [shift]; omega)⟩
  by_cases d : y.1<x.1
  · exact ⟨false,false,Prod.ext (by simp [shift]; omega) (by simp [shift]; omega)⟩
  by_cases l : x.2<y.2
  · exact ⟨true,true,Prod.ext (by simp [shift]; omega) (by simp [shift]; omega)⟩
  exact ⟨true,false,Prod.ext (by simp [shift]; omega) (by simp [shift]; omega)⟩

def tick (q : Position) (i : Move n) : Option Position :=
  let y := shift q.2 i.1 i.2.1
  if i.2.2.val=0 ∧ y.1<n ∧ y.2<n ∧ dist q.2 y=1 then
    some (swap q.2 y q.1,y)
  else none

def finish (n : Nat) (q : Position) :=
  decide (q.2=corner n) && (area n n).all (fun a=>decide (q.1 a=a))

def game (n : Nat) : Game n := ⟨Position,(id,corner n),tick,finish n⟩

theorem corner_in (h : 2≤n) : inside n (corner n) := by simp [inside,corner]; omega

theorem solved (h : Closed n A) : finish n (A,x)=true ↔ A=id ∧ x=corner n := by
  simp only [finish,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,amem]
  constructor
  · rintro ⟨p,e⟩
    refine ⟨funext (fun i=>?_ ),p⟩
    by_cases c : inside n i
    · exact e i c
    exact Classical.byContradiction (fun bad=>c (h i bad))
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,fun _ _=>rfl⟩

theorem sound {u : Moves n} (ok : inside n x)
    (p : (game n).play (A,x) u=some (B,y)) : Run n A B x y u.length := by
  induction u generalizing A x with
  | nil =>
    rw [Game.play_nil] at p
    have h := Option.some.inj p
    change (A,x)=(B,y) at h
    cases h
    exact .stop ok
  | cons i u ih =>
    rw [Game.play_cons] at p
    change (tick (A,x) i).bind _=some (B,y) at p
    unfold tick at p
    dsimp only at p
    split at p
    · rename_i h
      have good : inside n (shift x i.1 i.2.1) := ⟨h.2.1,h.2.2.1⟩
      exact .step ok good h.2.2.2 (ih good p)
    contradiction

theorem spell (h : 2≤n) (p : Run n A B x y k) :
    ∃ u : Moves n, u.length≤k ∧ (game n).play (A,x) u=some (B,y) := by
  induction p with
  | stop _ => exact ⟨[],Nat.zero_le _,Game.play_nil _ _⟩
  | @step A B x z y k _ insideZ one _ ih =>
    obtain ⟨u,hu,pu⟩ := ih
    obtain ⟨a,d,eq⟩ := shift_complete one
    let i : Move n := (a,d,⟨0,by omega⟩)
    have e : (game n).step (A,x) i=some (swap x z A,z) := by
      change tick (A,x) i=_
      simp [tick,i,eq,insideZ.1,insideZ.2,one]
    refine ⟨i::u,Nat.succ_le_succ hu,?_⟩
    rw [Game.play_cons,e]
    exact pu

-- 正向覆盖只用可解盘的真上界加逆路。反向不假设待测状态已给出可达证明。
theorem bounded (h : 2≤n) (all : Major n b) :
    Major n k ↔ (game n).Return b (min k b) := by
  constructor
  · intro r u _ t p
    change Position at t
    obtain ⟨A,x⟩ := t
    have start := sound (A:=id) (corner_in h) p
    have sol : Solvable n A x := ⟨_,start.reverse⟩
    have short : Run n A id x (corner n) (min k b) := by
      by_cases le : k≤b
      · rw [Nat.min_eq_left le]; exact r A x sol
      rw [Nat.min_eq_right (by omega)]
      exact all A x sol
    obtain ⟨v,lv,pv⟩ := spell h short
    refine ⟨v,lv,(id,corner n),pv,?_⟩
    exact (solved (A:=id) (x:=corner n) (n:=n)
      (by intro z e; exact (e rfl).elim)).mpr ⟨rfl,rfl⟩
  intro r A x sol
  have cap := all A x sol
  obtain ⟨u,lu,pu⟩ := spell h cap.reverse
  obtain ⟨v,lv,t,pv,q⟩ := r u lu (A,x) pu
  change Position at t
  obtain ⟨B,y⟩ := t
  have inX : inside n x := by cases cap <;> assumption
  have endp := sound (A:=A) (B:=B) (y:=y) inX pv
  have good := (reached ((cap.reverse.trans endp).reverse)).2.1
  obtain ⟨rfl,rfl⟩ := (solved (x:=y) good).mp q
  exact endp.weaken (Nat.le_trans lv (Nat.min_le_left _ _))

theorem correct (h : 2≤n) :
    threshold slider n k ↔ (game n).Return (2^64*n^3) (min k (2^64*n^3)) :=
  (slider_true h).trans (bounded h (cubic_all h))

#print axioms sound
#print axioms spell
#print axioms correct
end SizeGate.Word.Slide
