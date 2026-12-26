-- SPDX-License-Identifier: MIT
import GridPotential

/-!
把固定奇偶矩阵与一个失配位、一个截断分支写成实际公式。
系数表可随维数预先选定，公式大小二次。选择系数表的朴素贪心
会枚举所有长度 m 的串，因此这里只给出实例族和题面尺寸。
-/
namespace Grid.Dense
open PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m n : Nat} {J : Type}

def dot : (n : Nat) → Bits n → (Fin n → Form J) → Form J
  | 0,_,_ => lit false
  | n+1,a,f => neq (if a 0 then f 0 else lit false) (dot n (tail a) (fun i => f i.succ))

theorem dot_eq (a : Bits m) (f : Fin m → Form J) (v : J → Bool) :
    (dot m a f).eval v = parity m a (fun i => (f i).eval v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [dot,parity,eval_neq,ih]
    cases a 0 <;> rfl

theorem dot_size (a : Bits m) (f : Fin m → Form J) (small : ∀ i, (f i).size=1) :
    (dot m a f).size ≤ 2*m+1 := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have next := ih (tail a) (fun i => f i.succ) (fun i => small _)
    cases e : a 0 <;> simp only [dot,e,if_true,Bool.false_eq_true,if_false,neq,size,small] <;> omega

abbrev width (m : Nat) := length m + (m+radius m)
abbrev Formula (m : Nat) := Statement (width m) (Fin m)
def full (w : Bits (length m)) (s : Bits m) (u : Bits (radius m)) := cat w (cat s u)
def key (t : Bits m) (w : Bits (length m)) := full w t (zeros _)

def check (m : Nat) : Formula m :=
  each (fun i : Fin (length m) => equal (atom (.inl (leftIdx (m+radius m) i)))
    (dot m (basis m i) (fun j => atom (.inr j))))

def fixed (m : Nat) : Formula m :=
  each (fun i : Fin m => equal (atom (.inl (rightIdx (length m) (leftIdx (radius m) i))))
    (atom (.inr i)))

def bill (m j : Nat) : Formula m :=
  each (fun i : Fin (radius m) =>
    equal (atom (.inl (rightIdx (length m) (rightIdx m i)))) (lit (unary (radius m) j i)))

def script (m : Nat) : Formula m :=
  either (bill m (radius m))
    (yes (check m) (either (bill m 1) (yes (fixed m) (bill m 0))))

theorem check_eq (w : Bits (length m)) (s x : Bits m) (u : Bits (radius m)) :
    Holds (check m) (full w s u) x ↔ w = code x := by
  simp only [Holds,check,full,each_eval,eval_equal,dot_eq,eval_atom,leftVal,rightVal,catL,
    beq_iff_eq]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem fixed_eq (w : Bits (length m)) (s x : Bits m) (u : Bits (radius m)) :
    Holds (fixed m) (full w s u) x ↔ s = x := by
  simp only [Holds,fixed,full,each_eval,eval_equal,eval_atom,leftVal,rightVal,catL,catR,
    beq_iff_eq]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem bill_eq (w : Bits (length m)) (s x : Bits m) (u : Bits (radius m)) (j : Nat) :
    Holds (bill m j) (full w s u) x ↔ u = unary (radius m) j := by
  simp only [Holds,bill,full,each_eval,eval_equal,eval_atom,leftVal,eval_lit,catR,
    beq_iff_eq]
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

theorem holds (w : Bits (length m)) (s x : Bits m) (u : Bits (radius m)) :
    Holds (script m) (full w s u) x ↔
      u = unary _ (radius m) ∨ w = code x ∧ (u = unary _ 1 ∨ s=x ∧ u = unary _ 0) := by
  have a := check_eq w s x u
  have b := fixed_eq w s x u
  have c := bill_eq w s x u
  unfold Holds at *
  simp only [script,eval_either,eval_yes,Bool.or_eq_true,Bool.and_eq_true,a,b,c]

#print axioms dot_eq
#print axioms dot_size
#print axioms holds

def bound (m : Nat) := length m * (2*m+4)+4*m+12*radius m+9

theorem cost (m : Nat) : (script m).size ≤ bound m := by
  have boxes : (check m).size ≤ length m * (2*m+4)+1 := by
    apply each_size (k:=2*m+3)
    intro i
    let f : Fin m → Formula m := fun j => atom (.inr j)
    have h := dot_size (basis m i) f (fun _ => rfl)
    change 1+(dot m (basis m i) f).size+1 ≤ _
    omega
  have eq : (fixed m).size ≤ m*4+1 := each_size (k:=3) _ (fun _ => Nat.le_refl _)
  have pay (j : Nat) : (bill m j).size ≤ radius m*4+1 :=
    each_size (k:=3) _ (fun _ => Nat.le_refl _)
  have a := pay (radius m)
  have b := pay 1
  have c := pay 0
  simp only [script,either,yes,size,bound]
  omega

theorem decompose (z : Bits (width m)) :
    ∃ (w : Bits (length m)) (s : Bits m) (u : Bits (radius m)), z = full w s u := by
  let d := tailPart (length m) (m + radius m) z
  refine ⟨headPart (length m) (m + radius m) z,headPart m (radius m) d,
    tailPart m (radius m) d,?_⟩
  rw [full,cat_both]
  exact (cat_both _ _ z).symm

#print axioms cost
#print axioms decompose

end Grid.Dense
