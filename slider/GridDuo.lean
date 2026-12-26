-- SPDX-License-Identifier: MIT
import GridMatchBits

/-!
把任意全称字编码成两个相同副本再接零。所有前缀均可自由印刷，
末位费用固定为零。费用一的分支对每个前缀可用，方向是中心指示位。
费用零的分支仅在有证书的中心开放，方向一律为零。
-/
namespace Grid.Duo
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m r : Nat}

abbrev dim (m : Nat) := m+m+1
abbrev Word (m : Nat) := Bits (dim m)
abbrev Key (m : Nat) := Bits (dim m+1)
abbrev Field (m r : Nat) := PuzzleLogic.Raw (dim m+1) r

def center (x : Bits m) : Word m := cat (cat x x) zero1
def left (w : Word m) := headPart m m (headPart (m+m) 1 w)
def right (w : Word m) := tailPart m m (headPart (m+m) 1 w)
def last (w : Word m) := tailPart (m+m) 1 w 0
def marked (w : Word m) := left w=right w ∧ last w=false
def print (w : Word m) : Key m := cat w zero1

theorem pair (x y : Bits m) (b : Bool) :
    left (cat (cat x y) (bit b)) = x ∧ right (cat (cat x y) (bit b)) = y ∧
    last (cat (cat x y) (bit b)) = b := by
  simp [left,right,last,bit]

theorem known (x : Bits m) : left (center x) = x ∧ marked (center x) := by
  simp [center,zero1,marked,left,right,last,bit]

theorem canonical (w : Word m) (h : marked w) : w=center (left w) := by
  have fixed : tailPart (m+m) 1 w=zero1 := by
    funext i
    rw [show i=0 by exact Fin.ext (by omega)]
    exact h.2
  have equal : cat (left w) (left w) = headPart (m+m) 1 w :=
    (congrArg (cat (left w)) h.1).trans (cat_both _ _ _)
  rw [center,equal,←fixed,cat_both]

theorem apart (u w : Word m) (a : marked u) (b : marked w)
    (near : distance u w ≤ 1) : u=w := by
  rw [canonical u a,canonical w b,center,center,distance_cat,distance_cat,ham_refl] at near
  have eq : left u=left w := ham_zero.mp (by omega)
  exact (canonical u a).trans ((congrArg center eq).trans (canonical w b).symm)

def input (r : Nat) (i : Fin m) : Field m r :=
  some (.inl (leftIdx 1 (leftIdx 1 (leftIdx m i))))

def duplicate (r : Nat) (i : Fin m) : Field m r :=
  some (.inl (leftIdx 1 (leftIdx 1 (rightIdx m i))))

def extra (m r : Nat) : Field m r := some (.inl (leftIdx 1 (rightIdx (m+m) 0)))
def fee (m r : Nat) : Field m r := some (.inl (rightIdx (dim m) 0))

def lift (m r : Nat) : Sum (Fin m) (Fin r) → Field m r
  | .inl i => input r i
  | .inr i => some (.inr i)

def marker (m r : Nat) : Form (Field m r) :=
  yes (Census.identical (input (m:=m) r) (duplicate r)) (neg (atom (extra m r)))

def formula (f : Statement m (Fin r)) : Form (Field m r) :=
  let test := marker m r
  let money := atom (fee m r)
  let dir := atom none
  either (yes (neg money) (yes test (yes (f.rename (lift m r)) (neg dir))))
    (yes money (equal dir test))

theorem marker_eval (w : Word m) (z b : Bool) (y : Bits r) :
    eval (rawInput z (cat w (bit b)) y) (marker m r) = true ↔ marked w := by
  let e := rawInput z (cat w (bit b)) y
  have getA : (fun i : Fin m => e (input r i))=left w := by
    funext i
    simp only [e,input,rawInput,Logic.put,leftVal,catL,left,headPart]
  have getB : (fun i : Fin m => e (duplicate r i))=right w := by
    funext i
    simp only [e,duplicate,rawInput,Logic.put,leftVal,catL,right,tailPart,headPart]
  have getC : e (extra m r)=last w := by
    simp only [e,extra,rawInput,Logic.put,leftVal,catL,last,tailPart]
  change eval e (marker m r) = true ↔ _
  simp only [marker,eval_yes,Bool.and_eq_true,Census.identical_eval,getA,getB,
    eval_neg,eval_atom,getC,marked]
  cases last w <;> simp

#print axioms known
#print axioms canonical
#print axioms apart
#print axioms marker_eval

/-- 主分支使取得的证书可见。副分支不约束任何证书位。 -/
theorem evaluate (f : Statement m (Fin r)) (w : Word m) (z b : Bool) (y : Bits r) :
    Directed (formula f) (cat w (bit b)) (z,y) ↔
      (b=false ∧ marked w ∧ Holds f (left w) y ∧ z=false) ∨
      (b=true ∧ (z=true ↔ marked w)) := by
  let e := rawInput z (cat w (bit b)) y
  have view : (fun j => e (lift m r j))=labels (left w) y := by
    funext j
    cases j <;>
      simp only [e,lift,input,rawInput,Logic.put,labels,stitch,catL,left,headPart]
  have value : e (fee m r)=b := by
    simp only [e,fee,rawInput,Logic.put,leftVal,catR,bit]
  have dir : e none=z := rfl
  have tag : eval e (marker m r)=true ↔ marked w := marker_eval w z b y
  change eval e (formula f)=true ↔ _
  simp only [formula,eval_yes,eval_either,eval_neg,eval_atom,eval_equal,value,dir,
    rename_eval,view,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,Holds,←tag]
  cases z <;> cases b <;> cases eval e (marker m r) <;> simp

theorem size (f : Statement m (Fin r)) : (formula f).size ≤ f.size+8*m+32 := by
  have test : (Census.identical (input (m:=m) r) (duplicate r)).size ≤ m*4+1 :=
    each_size (k:=3) _ (fun _ => Nat.le_refl _)
  simp only [formula,marker,yes,neg,equal,either,Form.size,rename_size]
  omega

theorem cost (w v : Word m) (b : Bool) :
    distance (print w) (cat v (bit b)) = distance w v + b.toNat := by
  rw [print,distance_cat]
  cases b <;> rfl

theorem split (k : Key m) : ∃ v : Word m, ∃ b, k=cat v (bit b) := by
  let x := tailPart (dim m) 1 k
  have eq : x=bit (x 0) := by
    funext i
    rw [show i=0 by exact Fin.ext (by omega)]
    rfl
  exact ⟨_,_,(cat_both _ _ k).symm.trans (congrArg (cat (headPart (dim m) 1 k)) eq)⟩

theorem reserve (f : Statement m (Fin r)) (w : Word m) (y : Bits r) :
    ∃ z : Bool, Directed (formula f) (cat w one1) (z,y) := by
  by_cases mark : marked w
  · exact ⟨true,(evaluate _ _ _ _ _).mpr (.inr ⟨rfl,by simp [mark]⟩)⟩
  exact ⟨false,(evaluate _ _ _ _ _).mpr (.inr ⟨rfl,by simp [mark]⟩)⟩

theorem live (f : Statement m (Fin r)) : Feasible (Directed (formula f)) := by
  obtain ⟨i,ok⟩ := reserve f (center (zeros m)) (zeros r)
  exact ⟨_,_,ok⟩

#print axioms evaluate
#print axioms size
#print axioms cost
#print axioms split
#print axioms reserve
#print axioms live


def Cheap (f : Statement m (Fin r)) (w : Word m) :=
  marked w ∧ ∃ y, Holds f (left w) y

def Fails (f : Statement m (Fin r)) (w : Word m) :=
  marked w ∧ ¬∃ y, Holds f (left w) y

variable {f : Statement m (Fin r)} {w : Word m} {k : Key m} {y : Bits r} {z : Bool}

theorem best (h : BestSide (Directed (formula f)) (print w) k (z,y)) :
    distance (print w) k ≤ 1 ∧ (distance (print w) k=0 ↔ Cheap f w) ∧
    (z=true ↔ Fails f w) := by
  obtain ⟨i,v⟩ := reserve f w (zeros r)
  have cap : distance (print w) k ≤ 1 := by
    have low := h.2 _ _ v
    rw [one1,cost,ham_refl] at low
    exact low
  have cheap : distance (print w) k=0 ↔ Cheap f w := by
    constructor
    · intro free
      have eq := ham_zero.mp free
      have ok := h.1
      rw [←eq,print,zero1,evaluate] at ok
      obtain ⟨_,mark,hit,_⟩ := ok.resolve_right (fun bad => Bool.false_ne_true bad.1)
      exact ⟨mark,y,hit⟩
    rintro ⟨mark,b,hit⟩
    have ok : Directed (formula f) (print w) (false,b) :=
      (evaluate _ _ _ _ _).mpr (.inl ⟨rfl,mark,hit,rfl⟩)
    have low := h.2 _ _ ok
    rw [ham_refl] at low
    exact Nat.eq_zero_of_le_zero low
  refine ⟨cap,cheap,?_⟩
  obtain ⟨u,b,rfl⟩ := split k
  rw [cost] at cap cheap
  rcases (evaluate f u z b y).mp h.1 with ⟨rfl,mark,hit,rfl⟩|⟨rfl,tag⟩
  · constructor
    · intro no
      contradiction
    rintro ⟨here,none⟩
    have same := apart w u here mark (by omega)
    subst u
    exact False.elim (none ⟨_,hit⟩)
  simp only [show Bool.toNat true=1 by rfl] at cap cheap
  have same := ham_zero.mp (show distance w u=0 by omega)
  subst u
  rw [tag]
  constructor
  · intro here
    refine ⟨here,fun yes => ?_⟩
    exact cheap.mpr ⟨here,yes⟩
  exact fun fail => fail.1

#print axioms best

end Grid.Duo
