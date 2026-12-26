-- SPDX-License-Identifier: MIT
-- 逐次扫描后继表。读取模式是显式计费函数，可由输入赋值表或选择程序实现。
import MDBSource
import MDFPriorityRecorded
namespace MDBudget.Priority
open MDFlow MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C]

def outB (g : T → Bill Bool) : Port T C → Bill (Port T C)
  | .tap t i =>
    let b := g t
    ⟨if b.val=i then .back t else .tap t i,b.time+1⟩
  | .back t =>
    let b := g t
    ⟨.tap t b.val,b.time+1⟩
  | .clock c i => .one (.clock c i)

theorem out_ok {g : T → Bill Bool} {ρ : T → Bool} {k : Nat}
    (u : ∀ t,(g t).val=ρ t) (h : ∀ t,(g t).time≤k) (i : Port T C) :
    (outB g i).val=out ρ i ∧ (outB g i).time≤k+1 := by
  cases i with
  | tap t b =>
    dsimp only [outB,out]
    rw [u t]
    exact ⟨rfl,Nat.succ_le_succ (h t)⟩
  | back t =>
    dsimp only [outB,out]
    rw [u t]
    exact ⟨rfl,Nat.succ_le_succ (h t)⟩
  | clock c b => exact ⟨rfl,by simp [outB,Bill.one]⟩

def walk (a : Source.Data T C) (g : T → Bill Bool) (p : Base T C) :
    Nat → Bill (List (Port T C))
  | 0 => .one []
  | d+1 =>
    let z := Source.forward a p
    match z.val with
    | none => ⟨[],z.time+1⟩
    | some i =>
      let b := outB g i
      let t := walk a g (some b.val) d
      ⟨i::t.val,z.time+b.time+t.time+1⟩

variable {a : Source.Data T C} {N : Net T C} {g : T → Bill Bool} {ρ : T → Bool}
  {k : Nat} {old xs : List (Port T C)}

theorem walk_ok (u : Source.Ready N old a)
    (f : ∀ t,(g t).val=ρ t) (h : ∀ t,(g t).time≤k)
    {p q : Base T C} (r : Follows N.wire ρ p xs q) :
    (walk a g p xs.length).val=xs ∧
    (walk a g p xs.length).time≤(Source.width N+k+3)*xs.length+1 := by
  induction r with
  | done => simp [walk,Bill.one]
  | @step p i xs _ e _ ih =>
    obtain ⟨v,w⟩ := Source.forward_ok u p
    obtain ⟨d,b⟩ := out_ok (g:=g) (ρ:=ρ) f h i
    rw [List.length_cons,walk]
    dsimp only
    rw [v,e,Nat.mul_succ]
    dsimp only
    rw [d,ih.1]
    exact ⟨rfl,by omega⟩

def replay (a : Source.Data T C) (g : T → Bill Bool) : Bill (List (Port T C)) :=
  let d := Input.size a.wire
  let z := walk a g none (d.val-1)
  ⟨z.val,d.time+z.time+1⟩

def replayCost (w k : Nat) := w+3+(w+k+3)*w

theorem replay_ok (u : Source.Ready N old a)
    (f : ∀ t,(g t).val=ρ t) (h : ∀ t,(g t).time≤k)
    (r : Route N.wire ρ xs) (l : xs.length+1=Source.width N) :
    (replay a g).val=xs ∧ (replay a g).time≤replayCost (Source.width N) k := by
  obtain ⟨_,e,_⟩ := r
  obtain ⟨v,w⟩ := walk_ok (g:=g) (ρ:=ρ) u f h e
  have p : Source.width N-1=xs.length := by omega
  have y : xs.length≤Source.width N := by omega
  have b := Nat.mul_le_mul_left (Source.width N+k+3) y
  dsimp only [replay,replayCost]
  rw [(Input.size_ok _).1,(Input.size_ok _).2,u.w,p]
  exact ⟨v,by omega⟩

#print axioms replay_ok
end MDBudget.Priority
