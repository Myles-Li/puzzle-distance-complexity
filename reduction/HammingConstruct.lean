-- SPDX-License-Identifier: MIT
import HammingFormula

/-! 单开关、双开关、保底位、轮流选择、三位保护和一元费用的公式构造。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {I J : Type} {n m s k : Nat}

def sat (f : Form I) (y : I → Bool) := eval y f=true
def singletonForm (f : Form I) : Statement 1 I :=
  either (atom (.inl 0)) (f.rename .inr)

theorem singleton_eval (f : Form I) (q : Bits 1) (y : I → Bool) :
    Holds (singletonForm f) q y ↔ single (sat f) q y := by
  simp [Holds,singletonForm,single,sat,rename_eval]

theorem singleton_size (f : Form I) : (singletonForm f).size=f.size+2 := by
  simp [singletonForm,either,size]
  omega

def pairForm (f : Form I) (g : Form J) : Statement 2 (Sum I J) :=
  let a := f.rename (fun i => .inr (.inl i))
  let b := g.rename (fun j => .inr (.inr j))
  yes (either (atom (.inl 0)) a) (either (atom (.inl 1)) (yes a b))

theorem pair_eval (f : Form I) (g : Form J) (q : Bits 2) (w : Sum I J → Bool) :
    Holds (pairForm f g) q w ↔
    double (sat f) (sat g) q (fun i => w (.inl i),fun j => w (.inr j)) := by
  simp [Holds,pairForm,double,sat,rename_eval]

def pairChange (f : Form I) (g : Form J) :
    Change (double (sat f) (sat g)) (Holds (pairForm f g)) where
  expand _ y := labels y.1 y.2
  project _ w := (fun i => w (.inl i),fun j => w (.inr j))
  good q _ h := (pair_eval _ _ q _).mpr h
  sound q w := (pair_eval _ _ q w).mp

theorem pair_size (f : Form I) (g : Form J) :
    (pairForm f g).size = 2*f.size+g.size+6 := by
  simp only [pairForm,yes,either,size,rename_size]
  omega

def guardForm (f : Statement s J) : Statement (s+1) J :=
  either (atom (.inl (rightIdx s 0))) (f.rename (bothMap (leftIdx 1) id))

theorem guard_eval (f : Statement s J) (q : Bits (s+1)) (y : J → Bool) :
    Holds (guardForm f) q y ↔ safe (Holds f) q y := by
  have e : (fun i => labels q y (bothMap (leftIdx 1) id i))=
      labels (headPart s 1 q) y := by
    funext i
    cases i <;> rfl
  simp only [Holds,guardForm,safe,eval_either,eval_atom,leftVal,rename_eval,e,
    Bool.or_eq_true,tailPart]

theorem guard_size (f : Statement s J) : (guardForm f).size=f.size+2 := by
  simp only [guardForm,either,size,rename_size]
  omega

def roleForm (t : Bits s) (f : Form (Fin s)) : Statement (s+s) Empty :=
  f.rename (fun i => .inl (if t i then leftIdx s i else rightIdx s i))

def roleChange (t : Bits s) (f : Form (Fin s)) :
    Change (gameBody t (sat f)) (Holds (roleForm t f)) where
  expand _ _ := Empty.elim
  project _ _ := ()
  good w _ h := by
    rw [Holds,roleForm,rename_eval]
    have e : (fun i => labels w (Empty.elim : Empty → Bool)
        (.inl (if t i then leftIdx s i else rightIdx s i)))=
        mergeRoles t (headPart s s w) (tailPart s s w) := by
      funext i
      cases u : t i <;> simp [mergeRoles,headPart,tailPart,u]
    rw [e]
    exact h
  sound w z h := by
    rw [Holds,roleForm,rename_eval] at h
    have e : (fun i => labels w z (.inl (if t i then leftIdx s i else rightIdx s i)))=
        mergeRoles t (headPart s s w) (tailPart s s w) := by
      funext i
      cases u : t i <;> simp [mergeRoles,headPart,tailPart,u]
    rw [e] at h
    exact h

def Change.guarded {Y Z : Type} {R : Bits s → Y → Prop} {T : Bits s → Z → Prop}
    (a : Change R T) : Change (safe R) (safe T) where
  expand q := a.expand (headPart s 1 q)
  project q := a.project (headPart s 1 q)
  good _ _ h := h.imp id (a.good _ _)
  sound _ _ h := h.imp id (a.sound _ _)

def gameChange (t : Bits s) (f : Form (Fin s)) :
    Change (safe (gameBody t (sat f))) (Holds (guardForm (roleForm t f))) :=
  (roleChange t f).guarded.comp (Change.same (fun q y => (guard_eval _ q y).symm))

def parityAtom : Sum (Fin s) J → Statement (TripleSize s) J
  | .inl i => neq (atom (.inl (firstPos i)))
      (neq (atom (.inl (secondPos i))) (atom (.inl (thirdPos i))))
  | .inr j => atom (.inr j)

def parityForm (f : Statement s J) := f.sub parityAtom

theorem parity_eval (f : Statement s J) (q : Bits (TripleSize s)) (y : J → Bool) :
    Holds (parityForm f) q y ↔ protectedRel (Holds f) q y := by
  have e : (fun i => eval (labels q y) (parityAtom (s:=s) i))=
      labels (parityRead s q) y := by
    funext i
    cases i <;> rfl
  rw [Holds,parityForm,sub_eval,e]
  rfl

theorem parity_size (f : Statement s J) : (parityForm f).size≤f.size*5 := by
  apply sub_size _ _ (by decide)
  intro i
  cases i <;> simp [parityAtom,neq,size]

-- 以任意位图公式输出一元代价。可行性和各输出位可以共享输入。
def priceForm (f : Form J) (c : Fin m → Form J) : Statement m J :=
  yes (f.rename .inr) (each (fun i => equal (atom (.inl i)) ((c i).rename .inr)))

theorem price_eval (f : Form J) (c : Fin m → Form J) (cost : (J → Bool) → Nat)
    (ok : ∀ y, sat f y → ∀ i, eval y (c i)=unary m (cost y) i)
    (q : Bits m) (y : J → Bool) :
    Holds (priceForm f c) q y ↔ price m (sat f) cost q y := by
  simp only [Holds,priceForm,price,sat,eval_yes,Bool.and_eq_true,each_eval,
    eval_equal,eval_atom,rename_eval,leftVal,rightVal,beq_iff_eq]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,funext (fun i => (e i).trans (ok y h i))⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,fun i => (ok y h i).symm⟩

theorem price_size (f : Form J) (c : Fin m → Form J) (small : ∀ i, (c i).size≤k) :
    (priceForm f c).size≤f.size+m*(k+3)+2 := by
  let e : Fin m → Statement m J := fun i => equal (atom (.inl i)) ((c i).rename .inr)
  have h := each_size (k:=k+2) e (fun i => by
    simp only [e,equal,size,rename_size]
    have := small i
    omega)
  change (f.rename (Sum.inr : J → Sum (Fin m) J)).size+(each e).size+1≤_
  rw [rename_size]
  change (each e).size≤m*(k+3)+1 at h
  omega

#print axioms singleton_eval
#print axioms pairChange
#print axioms pair_size
#print axioms guard_eval
#print axioms gameChange
#print axioms parity_eval
#print axioms parity_size
#print axioms price_eval
#print axioms price_size
end PuzzleLogic
