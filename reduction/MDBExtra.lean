-- SPDX-License-Identifier: MIT
import MDBOption
/-!
在任意三槽公式上恰好多出一个显式满足赋值。
新增 b=1 时强制原变量全为零，b=0 时恢复原公式。
每行的辅助位 y 始终等于前两个文字的析取，因此没有选择重数。
-/
namespace MDBudget.Extra
open MDFlow MDFlow.Bip MDFlow.Bip.Source
open MDFlow.Boolean (some_place)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 2600
variable {I J : Type} (F : MDFlow.Triple I J)

abbrev Var (I J : Type) := Option (Sum I J)
abbrev Row (I J : Type) := Sum I (J × Option Place)

def x (i : I) : Var I J := some (.inl i)
def y (j : J) : Var I J := some (.inr j)

def lit : Row I J → Place → Token (Var I J)
  | .inl _,.a => (none,false)
  | .inl i,_ => (x i,false)
  | .inr (_,none),.a => (none,true)
  | .inr (j,none),.b => (y j,true)
  | .inr (j,none),.c => (x (F.lit j .c).1,(F.lit j .c).2)
  | .inr (j,some .a),.a => (x (F.lit j .a).1,!(F.lit j .a).2)
  | .inr (j,some .b),.a => (x (F.lit j .b).1,!(F.lit j .b).2)
  | .inr (j,some .c),.a => (x (F.lit j .a).1,(F.lit j .a).2)
  | .inr (j,some .c),.b => (x (F.lit j .b).1,(F.lit j .b).2)
  | .inr (j,some .c),.c => (y j,false)
  | .inr (j,some _),_ => (y j,true)

def add : MDFlow.Triple (Var I J) (Row I J) :=
  ⟨MDFlow.optional (union F.atoms F.clauses),
    union F.atoms (pairs F.clauses (MDFlow.optional places)),lit F⟩

theorem sizes :
    n (add F)=n F+m F+1 ∧ m (add F)=n F+4*m F := by
  simp only [n,m,add,optional_size,union_size,pairs_len]
  exact ⟨trivial,rfl⟩

def base (z : Var I J → Bool) (i : I) := z (x i)
def aux (w : I → Bool) (j : J) :=
  decide (w (F.lit j .a).1=(F.lit j .a).2) || decide (w (F.lit j .b).1=(F.lit j .b).2)

def pack (b : Bool) (w : I → Bool) : Var I J → Bool
  | none => b
  | some (.inl i) => w i
  | some (.inr j) => aux F w j

def encode : Option (I → Bool) → Var I J → Bool
  | none => pack F true (fun _ => false)
  | some w => pack F false w

def decode (z : Var I J → Bool) : Option (I → Bool) :=
  if z none then none else some (base z)

def holds (z : Var I J → Bool) (r : Row I J) :=
  ∃ p,z (lit F r p).1=(lit F r p).2

theorem freeze (z : Var I J → Bool) (i : I) :
    holds F z (.inl i) ↔ (z none=true → base z i=false) := by
  simp only [holds,some_place,lit,base]
  cases z none <;> cases z (x i) <;> decide

theorem quad (p : Option Place → Prop) :
    (∀ t,p t) ↔ p none ∧ p (some .a) ∧ p (some .b) ∧ p (some .c) := by
  constructor
  · exact fun k => ⟨k _,k _,k _,k _⟩
  rintro ⟨u,v,w,a⟩ (_|(_|_|_)) <;> assumption

theorem relation (a b c h k : Bool) :
    ((h=true ∨ k=true ∨ c=true) ∧
      (a=false ∨ k=true ∨ k=true) ∧
      (b=false ∨ k=true ∨ k=true) ∧
      (a=true ∨ b=true ∨ k=false)) ↔
    k=(a || b) ∧ (h=false → a=true ∨ b=true ∨ c=true) := by
  cases a <;> cases b <;> cases c <;> cases h <;> cases k <;> decide

theorem negative (a b : Bool) : decide (a=b)=false ↔ a=(!b) := by
  cases a <;> cases b <;> decide

theorem local_ok (z : Var I J → Bool) (j : J) :
    (∀ r,holds F z (.inr (j,r))) ↔
    z (y j)=aux F (base z) j ∧
    (z none=false → ∃ p,base z (F.lit j p).1=(F.lit j p).2) := by
  have h := relation
    (decide (z (x (F.lit j .a).1)=(F.lit j .a).2))
    (decide (z (x (F.lit j .b).1)=(F.lit j .b).2))
    (decide (z (x (F.lit j .c).1)=(F.lit j .c).2)) (z none) (z (y j))
  simp only [quad,holds,some_place,lit,base,aux]
  simpa only [decide_eq_true_eq,negative] using h


theorem form (z : Var I J → Bool) :
    Satisfies (add F) z ↔
      (z none=true → ∀ i, base z i=false) ∧
      (∀ j,z (y j)=aux F (base z) j) ∧
      (z none=false → Satisfies F (base z)) := by
  constructor
  · intro a
    have k (j : J) := (local_ok F z j).mp (fun r => a (.inr (j,r)))
    exact ⟨fun h i => (freeze F z i).mp (a (.inl i)) h,fun j => (k j).1,
      fun h j => (k j).2 h⟩
  rintro ⟨h,yq,t⟩ (i|⟨j,r⟩)
  · exact (freeze F z i).mpr (fun e => h e i)
  exact (local_ok F z j).mpr ⟨yq j,fun e => t e j⟩ r

theorem forward (a : Option (I → Bool)) (h : Match.bonus (Satisfies F) a) :
    Satisfies (add F) (encode F a) ∧ decode (encode F a)=a := by
  rw [form]
  cases a with
  | none => exact ⟨⟨fun _ _ => rfl,fun _ => rfl,by intro e; contradiction⟩,rfl⟩
  | some w => exact ⟨⟨by intro e; contradiction,fun _ => rfl,fun _ => h⟩,rfl⟩

theorem backward (z : Var I J → Bool) (h : Satisfies (add F) z) :
    Match.bonus (Satisfies F) (decode z) ∧ encode F (decode z)=z := by
  obtain ⟨f,t,s⟩ := (form F z).mp h
  have unfold_z : pack F (z none) (base z)=z := by
    funext a
    rcases a with _|(i|j)
    · rfl
    · rfl
    exact (t j).symm
  rw [decode]
  cases e : z none with
  | false =>
    rw [e] at unfold_z
    exact ⟨s e,unfold_z⟩
  | true =>
    have zero : base z=fun _ => false := funext (f e)
    rw [e,zero] at unfold_z
    exact ⟨trivial,unfold_z⟩

theorem cardinal [DecidableEq I] :
    Card (Satisfies (add F)) (satCount F+1) :=
  transfer (Match.bonus_card (sat_card F)) (encode F) decode (forward F) (backward F)

theorem more [DecidableEq I] [DecidableEq J] : satCount (add F)=satCount F+1 :=
  Card.unique (sat_card (add F)) (cardinal F)

#print axioms forward
#print axioms backward
#print axioms more
end MDBudget.Extra
