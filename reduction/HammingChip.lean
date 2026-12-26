-- SPDX-License-Identifier: MIT
import HammingRotate
import AIG

/-! 把每个二元真值表编成四个与门，每条边可反相。
    两个子树各布置一次，左值决定读右值的哪一行。 -/
namespace PuzzleLogic.Chip
open AIG FormulaCompile DirectedTRVB
variable {I G H : Type}

def liftWire (e : G → H) : Wire I G → Wire I H
  | .inl i => .inl i
  | .inr g => .inr (e g)
def liftBit (e : G → H) (a : Bit I G) : Bit I H := (liftWire e a.1,a.2)

theorem lift_height (e : G → H) (u : G → Nat) (v : H → Nat)
    (same : ∀ g, v (e g)=u g) (a : Bit I G) :
    height v (liftBit e a).1=height u a.1 := by
  rcases a with ⟨i,b⟩
  cases i <;> simp [liftBit,liftWire,height,same]

theorem lift_val (e : G → H) (w : Wire I H → Bool) (a : Bit I G) :
    val w (liftBit e a)=val (fun i => w (liftWire e i)) a := rfl

theorem lift_eval {f : Circuit I G} {d : Circuit I H} (l : Layers f) (r : Layers d)
    (e : G → H) (a : ∀ g, d.left (e g)=liftBit e (f.left g))
    (b : ∀ g, d.right (e g)=liftBit e (f.right g)) (x : I → Bool) :
    val (assignment r x) (liftBit e f.output)=eval l x := by
  let w := fun i => assignment r x (liftWire e i)
  have ok : GateOK f w := by
    intro g
    have h := computes r x (e g)
    rw [a,b,lift_val,lift_val] at h
    exact h
  have z : (fun i => w (.inl i))=x := by
    funext i
    simp [w,liftWire,assignment,valueAt]
  have eq := AIG.unique l _ ok
  rw [z] at eq
  rw [eval,eq]
  rfl

theorem height_out {f : Circuit I G} (l : Layers f) :
    height l.level f.output.1≤l.depth := by
  cases f.output.1 with
  | inl i => exact Nat.zero_le _
  | inr g => exact l.limit g

inductive Local where
  | zero | low | high | last
  deriving DecidableEq

def localEnum : Enum Local :=
  ⟨[.zero,.low,.high,.last],by intro g; cases g <;> simp,by simp [Apart]⟩

abbrev Nodes (G H : Type) := Sum Local (Sum G H)
def insideL (g : G) : Nodes G H := .inr (.inl g)
def insideR (h : H) : Nodes G H := .inr (.inr h)
def signal (a : Local) : Bit I (Nodes G H) := (.inr (.inl a),false)

def pick (u v : Bool) (zero y : Bit I G) :=
  let base := if u=v then zero else y
  if u then flip base else base

theorem pick_val (w : Wire I G → Bool) (u v : Bool) (zero y : Bit I G)
    (hz : val w zero=false) : val w (pick u v zero y) = if val w y then v else u := by
  cases u <;> cases v <;> cases hy : val w y <;> simp [pick,val_flip,hz,hy]

theorem pick_level (u v : Bool) (zero y : Bit I G) {h : G → Nat} {k : Nat}
    (a : height h zero.1≤k) (b : height h y.1≤k) :
    height h (pick u v zero y).1≤k := by
  cases u <;> cases v <;> simp [pick,FormulaCompile.flip,a,b]

def join (ref : I) (t : Bool → Bool → Bool) (f : Circuit I G) (g : Circuit I H) :
    Circuit I (Nodes G H) where
  left
    | .inl .zero => (.inl ref,false)
    | .inl .low => flip (liftBit insideL f.output)
    | .inl .high => liftBit insideL f.output
    | .inl .last => flip (signal .low)
    | .inr (.inl i) => liftBit insideL (f.left i)
    | .inr (.inr j) => liftBit insideR (g.left j)
  right
    | .inl .zero => (.inl ref,true)
    | .inl .low => pick (t false false) (t false true) (signal .zero) (liftBit insideR g.output)
    | .inl .high => pick (t true false) (t true true) (signal .zero) (liftBit insideR g.output)
    | .inl .last => flip (signal .high)
    | .inr (.inl i) => liftBit insideL (f.right i)
    | .inr (.inr j) => liftBit insideR (g.right j)
  output := flip (signal .last)

variable {f : Circuit I G} {g : Circuit I H}

def level (l : Layers f) (r : Layers g) : Nodes G H → Nat
  | .inl .zero => l.depth+r.depth
  | .inl .low | .inl .high => l.depth+r.depth+1
  | .inl .last => l.depth+r.depth+2
  | .inr (.inl i) => l.level i
  | .inr (.inr j) => r.level j

theorem levelL (l : Layers f) (r : Layers g) (a : Bit I G) :
    height (level l r) (liftBit insideL a).1=height l.level a.1 :=
  lift_height _ _ _ (fun _ => rfl) _
theorem levelR (l : Layers f) (r : Layers g) (a : Bit I H) :
    height (level l r) (liftBit insideR a).1=height r.level a.1 :=
  lift_height _ _ _ (fun _ => rfl) _

def layers (ref : I) (t : Bool → Bool → Bool) (l : Layers f) (r : Layers g) :
    Layers (join ref t f g) where
  level := level l r
  depth := l.depth+r.depth+3
  limit i := by
    rcases i with i | i | i
    · cases i <;> simp [level] <;> omega
    · change l.level i<_
      have := l.limit i
      omega
    change r.level i<_
    have := r.limit i
    omega
  first i := by
    rcases i with i | i | i
    · have base : height (level l r) (liftBit insideL f.output).1 ≤ l.depth+r.depth+1 := by
        rw [levelL]; have := height_out l; omega
      cases i with
      | zero => exact Nat.zero_le _
      | low | high => exact base
      | last => exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_eq (levelL l r (f.left i))) (l.first i)
    exact Nat.le_trans (Nat.le_of_eq (levelR l r (g.left i))) (r.first i)
  second i := by
    rcases i with i | i | i
    · have base : height (level l r) (liftBit insideR g.output).1 ≤ l.depth+r.depth+1 := by
        rw [levelR]; have := height_out r; omega
      have z : height (level l r) (signal (G:=G) (H:=H) (I:=I) .zero).1≤l.depth+r.depth+1 :=
        Nat.le_refl _
      cases i with
      | zero => exact Nat.zero_le _
      | low => exact pick_level (t false false) (t false true) _ _ z base
      | high => exact pick_level (t true false) (t true true) _ _ z base
      | last => exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_eq (levelL l r (f.right i))) (l.second i)
    exact Nat.le_trans (Nat.le_of_eq (levelR l r (g.right i))) (r.second i)

theorem eval_join (ref : I) (t : Bool → Bool → Bool) (l : Layers f) (r : Layers g)
    (x : I → Bool) : eval (layers ref t l r) x=t (eval l x) (eval r x) := by
  let c := layers ref t l r
  let w := assignment c x
  have hl : val w (liftBit insideL f.output)=eval l x :=
    lift_eval l c insideL (fun _ => rfl) (fun _ => rfl) x
  have hr : val w (liftBit insideR g.output)=eval r x :=
    lift_eval r c insideR (fun _ => rfl) (fun _ => rfl) x
  have hz : val w (signal .zero)=false := by
    have q := computes c x (.inl .zero)
    change w (.inr (.inl .zero))=(w (.inl ref) && !w (.inl ref)) at q
    change w (.inr (.inl .zero))=_
    rw [q]
    cases w (.inl ref) <;> rfl
  have lo : val w (signal .low)=
      ((!eval l x) && (if eval r x then t false true else t false false)) := by
    have q := computes c x (.inl .low)
    change val w (signal .low)=(val w (flip (liftBit insideL f.output)) &&
      val w (pick (t false false) (t false true) (signal .zero) (liftBit insideR g.output))) at q
    rwa [val_flip,hl,pick_val _ _ _ _ _ hz,hr] at q
  have hi : val w (signal .high)=
      (eval l x && (if eval r x then t true true else t true false)) := by
    have q := computes c x (.inl .high)
    change val w (signal .high)=(val w (liftBit insideL f.output) &&
      val w (pick (t true false) (t true true) (signal .zero) (liftBit insideR g.output))) at q
    rwa [hl,pick_val _ _ _ _ _ hz,hr] at q
  have q := computes c x (.inl .last)
  change val w (signal .last)=(val w (flip (signal .low)) && val w (flip (signal .high))) at q
  change val w (flip (signal .last))=_
  rw [val_flip,q,val_flip,val_flip,lo,hi]
  cases eval l x <;> cases eval r x <;> simp

#print axioms eval_join
#print axioms lift_eval
#print axioms layers
end PuzzleLogic.Chip
