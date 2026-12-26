-- SPDX-License-Identifier: MIT
import HammingSlots

/-! 有限布尔公式的实际语法和大小。二元函数只需四位真值表。
    上游给出的电路可先用局部门约束改成含额外见证的公式。
    本文件不对任意函数或任意 Lean 命题假设存在小电路。 -/
namespace PuzzleLogic
open SwitchCost
variable {I J U V Y Z P W : Type} {n m s k K : Nat}

inductive Form (I : Type) where
  | lit (v : Bool)
  | atom (i : I)
  | op (f : Bool → Bool → Bool) (left right : Form I)

namespace Form
def eval (e : I → Bool) : Form I → Bool
  | lit b => b
  | atom i => e i
  | op f l r => f (eval e l) (eval e r)

def size : Form I → Nat
  | lit _ | atom _ => 1
  | op _ l r => size l+size r+1

def sub (f : I → Form J) : Form I → Form J
  | lit b => lit b
  | atom i => f i
  | op g l r => op g (sub f l) (sub f r)

def rename (f : I → J) (a : Form I) := a.sub (fun i => atom (f i))

theorem sub_eval (e : J → Bool) (f : I → Form J) (a : Form I) :
    eval e (a.sub f)=eval (fun i => eval e (f i)) a := by
  induction a with
  | lit _ => rfl
  | atom _ => rfl
  | op _ _ _ l r => simp [eval,sub,l,r]

theorem rename_eval (e : J → Bool) (f : I → J) (a : Form I) :
    eval e (a.rename f)=eval (fun i => e (f i)) a := by
  rw [rename,sub_eval]
  rfl

theorem sub_size (f : I → Form J) (a : Form I) (h : 1≤k)
    (u : ∀ i, (f i).size ≤ k) : (a.sub f).size ≤ a.size*k := by
  induction a with
  | lit _ => simpa [sub,size] using h
  | atom i => simpa [sub,size] using u i
  | op _ l r x y =>
    simp only [sub,size,Nat.add_mul,Nat.one_mul]
    omega

@[simp] theorem rename_size (f : I → J) (a : Form I) : (a.rename f).size=a.size := by
  induction a with
  | lit _ => rfl
  | atom _ => rfl
  | op _ _ _ hl hr =>
    unfold rename at *
    simp only [sub,size,hl,hr]

def yes (p q : Form I) := op (fun x y => x && y) p q
def either (p q : Form I) := op (fun x y => x || y) p q
def equal (p q : Form I) := op (fun x y => x == y) p q
def neq (p q : Form I) := op (fun x y => x != y) p q
def neg (p : Form I) := op (fun x _ => !x) p (lit false)

@[simp] theorem eval_yes (e : I → Bool) (p q : Form I) :
    eval e (yes p q)=(eval e p && eval e q) := rfl
@[simp] theorem eval_either (e : I → Bool) (p q : Form I) :
    eval e (either p q)=(eval e p || eval e q) := rfl
@[simp] theorem eval_equal (e : I → Bool) (p q : Form I) :
    eval e (equal p q)=(eval e p == eval e q) := rfl
@[simp] theorem eval_neq (e : I → Bool) (p q : Form I) :
    eval e (neq p q)=(eval e p != eval e q) := rfl
@[simp] theorem eval_neg (e : I → Bool) (p : Form I) :
    eval e (neg p)=(!eval e p) := rfl
@[simp] theorem eval_lit (e : I → Bool) (b : Bool) : eval e (.lit b)=b := rfl
@[simp] theorem eval_atom (e : I → Bool) (i : I) : eval e (.atom i)=e i := rfl

def every (h : J → Form I) : List J → Form I
  | [] => lit true
  | i::is => yes (h i) (every h is)

theorem every_eval (e : I → Bool) (h : J → Form I) (l : List J) :
    eval e (every h l)=true ↔ ∀ i, i∈l → eval e (h i)=true := by
  induction l with
  | nil => simp [every]
  | cons _ _ ih => simp [every,ih]

theorem every_size (h : J → Form I) (l : List J) (u : ∀ i, (h i).size ≤ k) :
    (every h l).size ≤ l.length*(k+1)+1 := by
  induction l with
  | nil => simp [every,size]
  | cons i l ih =>
    simp only [every,yes,size,List.length_cons,Nat.succ_mul]
    have := u i
    omega

def each (h : Fin n → Form I) := every h (indices n)

@[simp] theorem each_eval (e : I → Bool) (h : Fin n → Form I) :
    eval e (each h)=true ↔ ∀ i, eval e (h i)=true := by
  simp [each,every_eval]

theorem each_size (h : Fin n → Form I) (u : ∀ i, (h i).size ≤ k) :
    (each h).size ≤ n*(k+1)+1 := by simpa [each] using every_size h (indices n) u

end Form

/-- J 是额外见证的输入位置类型，s 位收费输入始终单独保留。 -/
abbrev Statement (s : Nat) (J : Type) := Form (Sum (Fin s) J)
def stitch (f : I → U) (g : J → U) : Sum I J → U
  | .inl i => f i
  | .inr j => g j

def bothMap (f : I → U) (g : J → V) : Sum I J → Sum U V
  | .inl i => .inl (f i)
  | .inr j => .inr (g j)

def labels (x : I → Bool) (y : J → Bool) : Sum I J → Bool := stitch x y
@[simp] theorem leftVal (x : I → Bool) (y : J → Bool) (i : I) :
    labels x y (.inl i)=x i := rfl
@[simp] theorem rightVal (x : I → Bool) (y : J → Bool) (j : J) :
    labels x y (.inr j)=y j := rfl

def Holds (f : Statement s J) (q : Bits s) (y : J → Bool) : Prop :=
  f.eval (labels q y)=true

/-- 转换可以添加局部可验的辅助位，但不允许改变收费坐标。
    两个方向给功能性变换，避免从等价的存在命题提取无复杂度依据的函数。 -/
structure Change (R : Bits s → Y → Prop) (T : Bits s → Z → Prop) where
  expand : Bits s → Y → Z
  project : Bits s → Z → Y
  good : ∀ q y, R q y → T q (expand q y)
  sound : ∀ q z, T q z → R q (project q z)

variable {R : Bits s → Y → Prop} {T : Bits s → Z → Prop}

def Change.same {B : Bits s → Y → Prop} (h : ∀ q y, R q y ↔ B q y) : Change R B where
  expand _ y := y
  project _ y := y
  good q y := (h q y).mp
  sound q y := (h q y).mpr

def Change.comp {B : Bits s → V → Prop} (a : Change R T) (b : Change T B) :
    Change R B where
  expand x y := b.expand x (a.expand x y)
  project x z := a.project x (b.project x z)
  good x y h := b.good x _ (a.good x y h)
  sound x z h := a.sound x _ (b.sound x z h)

theorem Change.feasible (a : Change R T) (h : Feasible R) : Feasible T := by
  obtain ⟨q,y,ok⟩ := h
  exact ⟨q,_,a.good q y ok⟩

variable {rule : Rules P W} {b : Bits s → P}

theorem Embed.change (u : Embed rule T K b) (a : Change R T) : Embed rule R K b := by
  refine ⟨fun z q y h => u.make z q _ (a.good q y h),?_⟩
  intro z w v h
  obtain ⟨q,t,ok,c⟩ := u.read z w v h
  exact ⟨q,_,a.sound q t ok,c⟩

def Engine.change (u : Engine rule T K b) (a : Change R T) : Engine rule R K b where
  encode z q y := u.encode z q (a.expand q y)
  decode z w :=
    let t := u.decode z w
    (t.1,a.project t.1 t.2)
  legal z q y h := u.legal z q _ (a.good q y h)
  bound z w v cap := ⟨a.sound _ _ (u.bound z w v cap).1,(u.bound z w v cap).2⟩

-- 用重命名把任意有限见证位置压成连续自然数下标。
structure Indexing (I : Type) (n : Nat) where
  slot : I → Fin n
  lookup : Fin n → I
  lookup_ok : ∀ i, lookup (slot i)=i

def Indexing.fin (n : Nat) : Indexing (Fin n) n := ⟨id,id,fun _ => rfl⟩
def Indexing.empty : Indexing Empty 0 := ⟨Empty.elim,Fin.elim0,fun i => Empty.elim i⟩

def Indexing.sum (a : Indexing I n) (b : Indexing J m) : Indexing (Sum I J) (n+m) where
  slot := stitch (fun i => leftIdx m (a.slot i)) (fun j => rightIdx n (b.slot j))
  lookup i := if h : i.val<n then .inl (a.lookup ⟨i.val,h⟩)
              else .inr (b.lookup ⟨i.val-n,by omega⟩)
  lookup_ok i := by
    cases i with
    | inl i =>
      simp [stitch,leftIdx,(a.slot i).isLt,a.lookup_ok]
    | inr j =>
      simp [stitch,rightIdx,show ¬n+(b.slot j).val<n by omega,b.lookup_ok]
      exact (congrArg b.lookup (show (⟨n+(b.slot j).val-n,by omega⟩ : Fin m)=b.slot j
        from Fin.ext (by simp; omega))).trans (b.lookup_ok j)

def component (k : Nat) : (n : Nat) → Fin n → Fin k → Fin (k*n)
  | 0,i,_ => Fin.elim0 i
  | n+1,i,j => Fin.cases (rightIdx (k*n) j) (fun l => leftIdx k (component k n l j)) i

theorem component_read (k n : Nat) (b : Bits (k*n)) (i : Fin n) (j : Fin k) :
    unflatten k n b i j=b (component k n i j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    apply Fin.cases (motive:=fun i => unflatten k (n+1) b i j=b (component k (n+1) i j))
    · rfl
    intro l
    simp only [unflatten,component,Fin.cases_succ,ih]
    rfl

def chunk (s m : Nat) := Indexing.sum (Indexing.fin s) (Indexing.fin m)

def uncomponent (k : Nat) : (n : Nat) → Fin (k*n) → Fin n × Fin k
  | 0,i => Fin.elim0 i
  | n+1,i =>
    match (chunk (k*n) k).lookup i with
    | .inl w => ((uncomponent k n w).1.succ,(uncomponent k n w).2)
    | .inr j => (0,j)

theorem chunkL (i : Fin s) : (chunk s m).lookup (leftIdx m i)=.inl i :=
  (chunk s m).lookup_ok (.inl i)
theorem chunkR (j : Fin m) : (chunk s m).lookup (rightIdx s j)=.inr j :=
  (chunk s m).lookup_ok (.inr j)

theorem component_inv (k n : Nat) (i : Fin n) (j : Fin k) :
    uncomponent k n (component k n i j)=(i,j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    apply Fin.cases (motive:=fun i => uncomponent k (n+1) (component k (n+1) i j)=(i,j))
    · simp only [component,uncomponent,Fin.cases_zero,chunkR]
    intro l
    simp only [component,uncomponent,Fin.cases_succ,chunkL,ih]

def Indexing.prod (a : Indexing I n) (b : Indexing J m) : Indexing (I × J) (m*n) where
  slot ij := component m n (a.slot ij.1) (b.slot ij.2)
  lookup v := (a.lookup (uncomponent m n v).1,b.lookup (uncomponent m n v).2)
  lookup_ok ij := by simp [component_inv,a.lookup_ok,b.lookup_ok]

def Indexing.renamed (a : Indexing J n) (f : Statement s J) : Statement s (Fin n) :=
  f.rename (bothMap id a.slot)

def Indexing.reindex (a : Indexing J n) (f : Statement s J) :
    Change (Holds f) (Holds (a.renamed f)) where
  expand _ y i := y (a.lookup i)
  project _ w j := w (a.slot j)
  good q y h := by
    rw [Holds,Indexing.renamed,Form.rename_eval]
    have eq : (fun i => labels q (fun j => y (a.lookup j)) (bothMap id a.slot i))=labels q y := by
      funext i
      cases i <;> simp [bothMap,a.lookup_ok]
    rw [eq]
    exact h
  sound q w h := by
    rw [Holds,Indexing.renamed,Form.rename_eval] at h
    have eq : labels q (fun j => w (a.slot j))=
        (fun i => labels q w (bothMap id a.slot i)) := by
      funext i
      cases i <;> rfl
    rw [Holds,eq]
    exact h

#print axioms Form.sub_size
#print axioms Form.each_size
#print axioms Embed.change
#print axioms Engine.change
#print axioms component_read
#print axioms Indexing.reindex
end PuzzleLogic
