-- SPDX-License-Identifier: MIT
-- 每个选择门增加两只时序门。负测试把相对时序颠倒。
import MDFCompile
namespace MDFlow.Priority
open MDScene Port DirectedTRVB

abbrev Selector (C : Type) := C × Bool
abbrev Tests (C : Type) := Sum C (Selector C × Bool)
abbrev New (V C : Type) := Port (Gate V C) (Tests C)
abbrev Pin (V C : Type) := Base (Gate V C) (Tests C)
variable {V C : Type}

def lift : Event V C → New V C
  | .tap t b => .tap t b
  | .back t => .back t
  | .clock c b => .clock (.inl c) b

def mark (s : Selector C) (i b : Bool) : New V C := .clock (.inr (s,i)) b

theorem lift_out (ρ : Gate V C → Bool) (p : Event V C) :
    out ρ (lift p)=lift (out ρ p) := by
  cases p <;> simp [out,lift] <;> split <;> rfl

def embed (p : Base (Gate V C) C) : Pin V C := p.map lift

def extend (f : Wire (Gate V C) C) : Pin V C → Pin V C
  | none => embed (f none)
  | some (.tap t b) => embed (f (some (.tap t b)))
  | some (.back t) => embed (f (some (.back t)))
  | some (.clock (.inl c) b) => embed (f (some (.clock c b)))
  | some (.clock (.inr p) b) => some (.clock (.inr p) b)

theorem extend_old (f : Wire (Gate V C) C) (p : Base (Gate V C) C) :
    extend f (embed p)=embed (f p) := by
  rcases p with _|(_|_|_) <;> rfl

theorem extend_inv (f g : Wire (Gate V C) C) (h : ∀ p,f (g p)=p) (z : Pin V C) :
    extend f (extend g z)=z := by
  have v (p : Base (Gate V C) C) : extend f (extend g (embed p))=embed p := by
    rw [extend_old,extend_old,h]
  rcases z with _|(⟨t,b⟩|⟨t⟩|⟨c|s,b⟩)
  · exact v none
  · exact v (some (.tap t b))
  · exact v (some (.back t))
  · exact v (some (.clock c b))
  · rfl

variable (S : Schema V C)

-- 出口后加标记。共同调用线后依次经过两个标记；正测试的候选返回线各加一个。
def post : New V C → New V C
  | .back (.inr s) => mark s false (S.neg s.1)
  | .tap (.inr s) i => if S.neg s.1 then tap (.inr s) i else mark s i true
  | .clock (.inr (s,i)) b =>
    if S.neg s.1=b then
      if i then back (.inr s) else mark s true b
    else if S.neg s.1 then mark s i b else tap (.inr s) i
  | p => p

def undo : New V C → New V C
  | .back (.inr s) => mark s true (S.neg s.1)
  | .tap (.inr s) i => if S.neg s.1 then tap (.inr s) i else mark s i true
  | .clock (.inr (s,i)) b =>
    if S.neg s.1=b then
      if i then mark s false b else back (.inr s)
    else if S.neg s.1 then mark s i b else tap (.inr s) i
  | p => p

-- 负测试只在候选入口之前加一个标记。
def pre : New V C → New V C
  | .tap (.inr s) i => if S.neg s.1 then mark s i false else tap (.inr s) i
  | .clock (.inr (s,i)) false => if S.neg s.1 then tap (.inr s) i else mark s i false
  | p => p

theorem inverses (p : New V C) :
    pre S (pre S p)=p ∧ post S (undo S p)=p ∧ undo S (post S p)=p := by
  cases p with
  | tap t i =>
    cases t with
    | inl _ => exact ⟨rfl,rfl,rfl⟩
    | inr s => cases h : S.neg s.1 <;> simp [pre,post,undo,mark,h]
  | back t =>
    cases t with
    | inl _ => exact ⟨rfl,rfl,rfl⟩
    | inr s => cases h : S.neg s.1 <;> simp [pre,post,undo,mark,h]
  | clock c b =>
    cases c with
    | inl _ => exact ⟨rfl,rfl,rfl⟩
    | inr t =>
      obtain ⟨s,i⟩ := t
      cases h : S.neg s.1 <;> cases i <;> cases b <;> simp [pre,post,undo,mark,h]

theorem inv (p : Pin V C) :
    (p.map (pre S)).map (pre S)=p ∧
    (p.map (undo S)).map (post S)=p ∧ (p.map (post S)).map (undo S)=p := by
  cases p with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some i =>
    obtain ⟨a,b,c⟩ := inverses S i
    exact ⟨congrArg some a,congrArg some b,congrArg some c⟩


variable [DecidableEq V] [DecidableEq C]

def wire (p : Pin V C) := (extend S.net.wire (p.map (post S))).map (pre S)
def rev (p : Pin V C) := (extend S.net.reverse (p.map (pre S))).map (undo S)

theorem left (p : Pin V C) : rev S (wire S p)=p := by
  rw [rev,wire,(inv S _).1,extend_inv _ _ S.net.left,(inv S _).2.2]

theorem right (p : Pin V C) : wire S (rev S p)=p := by
  rw [wire,rev,(inv S _).2.1,extend_inv _ _ S.net.right,(inv S _).1]

def net : Net (Gate V C) (Tests C) :=
  ⟨S.taps,union S.tests (double (double S.tests)),wire S,rev S,left S,right S,.inl S.guard⟩

theorem sizes : (net S).taps.seq.length=S.taps.seq.length ∧
    (net S).clocks.seq.length=5*S.tests.seq.length := by
  refine ⟨rfl,?_⟩
  change (union S.tests (double (double S.tests))).seq.length=_
  rw [union_size,double_size,double_size]
  omega

#print axioms left
#print axioms sizes
end MDFlow.Priority
