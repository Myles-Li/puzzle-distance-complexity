-- SPDX-License-Identifier: MIT
import MDFBudget
import MDBScan
/-!
从编译器写出的有限线路表读取正、反向后继。不把原始公式定义的网络
当作已编号的常数时间预言机，后续布局构造将按最坏扫描长度再收附加费用。
-/
namespace MDBudget.Source
open MDFlow MDScene DirectedTRVB
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 2000

variable {A B : Type} [DecidableEq A]

theorem seek_agree (x : A) (base y : B) (l : List (A × B))
    (hit : (x,y)∈l) (un : ∀ z,(x,z)∈l → z=y) :
    (Bill.seek x base l).val=y := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨i,v⟩ := e
    rw [Bill.seek]
    split
    · subst i
      exact un v (List.mem_cons_self _ _)
    apply ih _ (fun z m => un z (List.mem_cons_of_mem _ m))
    rcases List.mem_cons.mp hit with h|q
    · cases h; contradiction
    exact q

def backward (x : A) (base : A) : List (A × A) → Bill A
  | [] => ⟨base,1⟩
  | (i,j)::xs =>
    if x=j then ⟨i,1⟩ else
      let t := backward x base xs
      ⟨t.val,t.time+1⟩

theorem backward_ok (x base y : A) (l : List (A × A))
    (hit : (y,x)∈l) (un : ∀ z,(z,x)∈l → z=y) :
    (backward x base l).val=y ∧ (backward x base l).time≤l.length+1 := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    obtain ⟨i,j⟩ := e
    rw [backward,List.length_cons]
    split
    · subst j
      exact ⟨un i (List.mem_cons_self _ _),by dsimp only;omega⟩
    have m : (y,x)∈l := by
      rcases List.mem_cons.mp hit with h|q
      · cases h; contradiction
      exact q
    have k := ih m (fun z m => un z (List.mem_cons_of_mem _ m))
    exact ⟨k.1,Nat.succ_le_succ k.2⟩

def enumRows (l : List A) (e : Enum A) (h : l=e.seq) : Enum A :=
  ⟨l,h.symm ▸ e.every,h.symm ▸ e.clean⟩

theorem enumRows_eq (l : List A) (e : Enum A) (h : l=e.seq) : enumRows l e h=e := by
  subst l; rfl


structure Data (T C : Type) where
  taps : List T
  clocks : List C
  guard : T
  wire : List (Base T C × Base T C)
  trace : List (Port T C)

variable {T C : Type} [DecidableEq T] [DecidableEq C]
    {N : Net T C} {b : Data T C} {xs : List (Port T C)}

def width (N : Net T C) := 3*N.taps.seq.length+2*N.clocks.seq.length+1

structure Ready (N : Net T C) (xs : List (Port T C)) (b : Data T C) : Prop where
  t : b.taps=N.taps.seq
  c : b.clocks=N.clocks.seq
  g : b.guard=N.guard
  e : ∀ p q,(p,q)∈b.wire ↔ N.wire p=q
  w : b.wire.length=width N
  s : b.trace=xs

def forward (b : Data T C) (p : Base T C) := Bill.seek p none b.wire
def reverse (b : Data T C) (p : Base T C) := backward p none b.wire

theorem forward_ok (a : Ready N xs b) (p : Base T C) :
    (forward b p).val=N.wire p ∧ (forward b p).time≤width N+1 := by
  refine ⟨seek_agree p none _ _ ((a.e p _).mpr rfl) (fun z m => ((a.e p z).mp m).symm),?_⟩
  rw [←a.w]
  exact Bill.seek_time _ _ _

theorem reverse_ok (a : Ready N xs b) (p : Base T C) :
    (reverse b p).val=N.reverse p ∧ (reverse b p).time≤width N+1 := by
  rw [←a.w]
  exact backward_ok p none _ _ ((a.e _ p).mpr (N.right p))
    (fun z m => (N.left z).symm.trans (congrArg N.reverse ((a.e z p).mp m)))

/-- 运行时仅携带 b。其余参数全部为证明，不必求值语义网络 N。 -/
structure Safe (b : Data T C) : Prop where
  everyT : ∀ t,t∈b.taps
  everyC : ∀ c,c∈b.clocks
  cleanT : Apart b.taps
  cleanC : Apart b.clocks
  left : ∀ p,(reverse b (forward b p).val).val=p
  right : ∀ p,(forward b (reverse b p).val).val=p

theorem Ready.safe (a : Ready N xs b) : Safe b where
  everyT := by rw [a.t]; exact N.taps.every
  everyC := by rw [a.c]; exact N.clocks.every
  cleanT := by rw [a.t]; exact N.taps.clean
  cleanC := by rw [a.c]; exact N.clocks.clean
  left p := by rw [(reverse_ok a _).1,(forward_ok a _).1]; exact N.left _
  right p := by rw [(forward_ok a _).1,(reverse_ok a _).1]; exact N.right _

def network (b : Data T C) (a : Safe b) : Net T C where
  taps := ⟨b.taps,a.everyT,a.cleanT⟩
  clocks := ⟨b.clocks,a.everyC,a.cleanC⟩
  guard := b.guard
  wire p := (forward b p).val
  reverse p := (reverse b p).val
  left := a.left
  right := a.right

theorem network_eq (a : Ready N xs b) : network b a.safe=N := by
  have f : (fun p => (forward b p).val)=N.wire := funext (fun p => (forward_ok a p).1)
  have r : (fun p => (reverse b p).val)=N.reverse := funext (fun p => (reverse_ok a p).1)
  have extN {U V : Type} (p q : Net U V) (h₁ : p.taps=q.taps) (h₂ : p.clocks=q.clocks)
      (h₃ : p.guard=q.guard) (h₄ : p.wire=q.wire) (h₅ : p.reverse=q.reverse) : p=q := by
    cases p; cases q
    dsimp only at *
    subst_vars
    rfl
  exact extN _ _ (enumRows_eq _ _ a.t) (enumRows_eq _ _ a.c) a.g f r

open MDFlow.Input

def original {cs : Raw} (z : Input.Bundle cs) : Data (MDFlow.Input.T cs) (MDFlow.Input.C cs) :=
  ⟨z.taps,z.clocks,z.guard,z.wire,z.trace⟩

theorem ready_aux {cs : Raw} (z : Input.Bundle cs)
    (t : z.taps=(net cs).taps.seq) (c : z.clocks=(net cs).clocks.seq)
    (g : z.guard=(net cs).guard)
    (e : ∀ p q,(p,q)∈z.wire ↔ (net cs).wire p=q)
    (w : z.wire.length=MDFlow.Input.width cs) (s : z.trace=trace cs) :
    Ready (net cs) (trace cs) (original z) :=
  ⟨t,c,g,e,w,s⟩

theorem ready {cs : Raw} (h : Three cs) :
    Ready (net cs) (trace cs) (original (Input.build cs).val) :=
  let t := Input.correct h
  let w := Input.wire_table h
  ready_aux (Input.build cs).val t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 w.2.2.1 t.2.2.2.2.2.2

#print axioms network_eq
#print axioms ready


end MDBudget.Source
