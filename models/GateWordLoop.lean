-- SPDX-License-Identifier: MIT
-- 普通 Loopover：每次只沿选定的一行或一列循环移动一格。按输入顺序左乘。
import GateWordPlay
namespace SizeGate.Word.Loop
open Rect Rect.P
set_option maxHeartbeats 1100000
variable {n k b : Nat} {p q : Board n n}

def check : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, f => check n (fun i => f i.castSucc) && f (Fin.last n)

theorem checked (n : Nat) (f : Fin n → Bool) :
    check n f=true ↔ ∀ i, f i=true := by
  induction n with
  | zero => exact ⟨fun _ i=>Fin.elim0 i,fun _=>rfl⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,d⟩ i
      by_cases e : i.val=n
      · have same : i=Fin.last n := Fin.ext e
        rw [same]
        exact d
      let v : Fin n := ⟨i.val,by omega⟩
      have eq : i=v.castSucc := Fin.ext rfl
      rw [eq]
      exact a v
    exact fun h=>⟨fun _=>h _,h _⟩

def finish (p : Board n n) : Bool :=
  check n (fun i => check n (fun j => decide (p (i,j)=(i,j))))

theorem solved : finish p=true ↔ p=1 := by
  simp only [finish,checked,decide_eq_true_eq]
  constructor
  · intro h
    apply P.ext
    rintro ⟨i,j⟩
    exact h i j
  rintro rfl _ _
  rfl

def spin (h : 2≤n) : Move n → Board n n
  | (false,false,i) => R i (rot h)
  | (false,true,i) => R i (rot h).rev
  | (true,false,j) => C j (rot h)
  | (true,true,j) => C j (rot h).rev

theorem step (h : 2≤n) (a : Move n) : Rect.Unit (spin h a) := by
  rcases a with ⟨_|_,_|_,j⟩
  · exact .right j h
  · exact .left j h
  · exact .down j h
  · exact .up j h

theorem letter (h : 2≤n) (a : Rect.Unit q) : ∃ i,spin h i=q := by
  cases a with
  | right i _ => exact ⟨(false,false,i),rfl⟩
  | left i _ => exact ⟨(false,true,i),rfl⟩
  | down j _ => exact ⟨(true,false,j),rfl⟩
  | up j _ => exact ⟨(true,true,j),rfl⟩

def game (h : 2≤n) : Game n :=
  ⟨Board n n,1,fun p i => some (spin h i*p),finish⟩

theorem sound (h : 2≤n) (u : Moves n) :
    ∃ q : Board n n, Steps u.length q ∧
      ∀ p : Board n n, (game h).play p u=some (q*p) := by
  induction u with
  | nil => exact ⟨1,.nil,fun _=>Game.play_nil _ _⟩
  | cons i u ih =>
    obtain ⟨q,legal,exec⟩ := ih
    have e := (Steps.unit (step h i)).cat legal
    rw [Nat.add_comm] at e
    refine ⟨q*spin h i,e,?_⟩
    intro p
    rw [Game.play_cons]
    exact exec (spin h i*p)

theorem spell (h : 2≤n) (path : Steps k q) :
    ∃ u : Moves n, u.length=k ∧
      ∀ p : Board n n, (game h).play p u=some (q*p) := by
  induction path with
  | nil => exact ⟨[],rfl,fun _=>Game.play_nil _ _⟩
  | @snoc k p q _ unit ih =>
    obtain ⟨u,lu,exec⟩ := ih
    obtain ⟨i,rfl⟩ := letter h unit
    refine ⟨u++[i],by rw [List.length_append,lu]; rfl,?_⟩
    intro f
    rw [Game.play_join,exec]
    change (game h).play (p*f) [i]=_
    rw [Game.play_cons]
    exact Game.play_nil _ _

-- 对标准盘的步骤词求逆，即得把扰动盘复原的步骤词，反之亦然。
theorem bounded (h : 2≤n) (all : Bounds n n b) :
    Bounds n n k ↔ (game h).Return b (min k b) := by
  constructor
  · intro r u lu t e
    obtain ⟨p,legal,f⟩ := sound h u
    have eq : t=p := Option.some.inj (e.symm.trans (f 1))
    subst t
    have short : Short (min k b) p := by
      by_cases le : k≤b
      · rw [Nat.min_eq_left le]
        exact r p ⟨_,legal⟩
      rw [Nat.min_eq_right (by omega)]
      exact ⟨_,lu,legal⟩
    obtain ⟨d,ld,path⟩ := short.rev
    obtain ⟨v,lv,go⟩ := spell h path
    exact ⟨v,lv ▸ ld,p.rev*p,go p,solved.mpr (rev_cancel _)⟩
  intro r p reachable
  obtain ⟨d,ld,path⟩ := all p reachable
  obtain ⟨u,lu,go⟩ := spell h path
  obtain ⟨v,lv,z,out,done⟩ := r u (by omega) p (go 1)
  obtain ⟨q,pay,back⟩ := sound h v
  have eq : q*p=z := Option.some.inj ((back p).symm.trans out)
  have inv : q=p.rev := by
    have f : q*p=1 := eq.trans (solved.mp done)
    calc
      q = (q*p)*p.rev := by rw [assoc,cancel_rev,mul_one]
      _ = p.rev := by rw [f,one_mul]
  subst q
  exact ⟨v.length,Nat.le_trans lv (Nat.min_le_left _ _),pay.rev⟩

theorem correct (h : 2≤n) :
    threshold loopover n k ↔ (game h).Return (2^11*n^2) (min k (2^11*n^2)) := by
  obtain ⟨diam,_,cap⟩ := loopover_spec n h
  exact (loopover_true h).trans (bounded h (fun p e => (diam.1 p e).extend cap))

#print axioms sound
#print axioms spell
#print axioms correct
end SizeGate.Word.Loop
